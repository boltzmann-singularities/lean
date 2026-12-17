module

public import Landau.Conservation.Statement
public import Landau.Conservation.Time
public import Landau.Data.Statements

/-!
# Conservation of mass, momentum and energy, including the trace

Theorem 1 (`theo:main`), §4.1. The moments in physical coordinates agree
with those in the moving variables at every time. The weighted L¹ trace
carries the three conservation laws through the focus. All the moments,
including those used to pass to the limit, are absolutely convergent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau

open Conservation

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Each invariant gives a conserved and absolutely integrable physical
moment on every pre-focusing slice. -/
theorem conserves_test (ht : t ∈ Ico (0 : ℝ) 1) (p : Invariant) :
    Conserves ε (fun z => physical ε g t z.1 z.2) p.test := by
  refine ⟨(measurePreserving_flight_shear (1 - t)).integrable_comp_of_integrable
    (hg.integrable_tested ht p), ?_⟩
  have he (r : ℝ) :
      (∫ z : Phase, p.test z.2 * physical ε g r z.1 z.2 ∂volume.prod volume) =
        movingMoment ε p g r :=
    integral_flight_shear (1 - r) (tested ε p (g r))
  simp only [← hg.datum_eq, he, hg.movingMoment_eq ht]

/-- Conservation of mass, all components of momentum and kinetic energy
before the singular time. -/
theorem conserves (ht : t ∈ Ico (0 : ℝ) 1) :
    ConservationLaws ε (fun z => physical ε g t z.1 z.2) :=
  ⟨hg.conserves_test ht .mass, fun i => hg.conserves_test ht (.coordinate i),
    hg.conserves_test ht .energy⟩

end Controlled

namespace ConservationLaws

variable {ε : ℝ} {F : Phase → ℝ} {f : Gas}

/-- Read off one scalar moment from the conservation laws. -/
theorem for_test (hc : ConservationLaws ε F) (p : Invariant) : Conserves ε F p.test := by
  cases p with
  | mass => exact hc.1
  | coordinate i => exact hc.2.1 i
  | energy => exact hc.2.2

/-- The integrability needed to compare two weighted densities. -/
theorem integrable_weight (hc : ConservationLaws ε F) :
    Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * F z) (volume.prod volume) := by
  simp only [add_mul]
  exact hc.1.1.add hc.2.2.1

private theorem trace_test (hc : ∀ t ∈ Ico (0 : ℝ) 1,
    ConservationLaws ε (fun z => f t z.1 z.2)) (hF : Trace f F) (p : Invariant) :
    Conserves ε F p.test := by
  have hi : Integrable (fun z : Phase => p.test z.2 * F z) (volume.prod volume) := by
    refine hF.2.2.1.abs.mono'
      ((p.continuous_test.comp continuous_snd).mul hF.1.continuous).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖z.2‖ ^ 2),
      ← bracket_sq]
    exact mul_le_mul_of_nonneg_right (p.abs_test_le _) (abs_nonneg _)
  refine ⟨hi, sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hF.2.2.2 ?_))⟩
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  have ht' := (hc t ht).for_test p
  have hd : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * |f t z.1 z.2 - F z|)
      (volume.prod volume) := by
    refine (((hc t ht).integrable_weight.sub hF.2.2.1).abs).congr (.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖z.2‖ ^ 2)]
  rw [← ht'.2, ← integral_sub hi ht'.1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hd (.of_forall fun z => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_sub_comm, ← bracket_sq]
  exact mul_le_mul_of_nonneg_right (p.abs_test_le _) (abs_nonneg _)

/-- The weighted L¹ trace of any conserving flow inherits its three laws. -/
theorem of_trace (hc : ∀ t ∈ Ico (0 : ℝ) 1,
    ConservationLaws ε (fun z => f t z.1 z.2)) (hF : Trace f F) : ConservationLaws ε F :=
  ⟨trace_test hc hF .mass, fun i => trace_test hc hF (.coordinate i), trace_test hc hF .energy⟩

end ConservationLaws

/-- Theorem 1, equality of each moment at the focusing trace to its
prescribed initial value. -/
theorem Controlled.conserves_trace {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {F : Phase → ℝ}
    (hg : Controlled ε C g) (hF : Trace (physical ε g) F) : ConservationLaws ε F :=
  ConservationLaws.of_trace (fun _ ht => hg.conserves ht) hF

end Landau
