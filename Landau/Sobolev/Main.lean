module

public import Landau.Sobolev.Embedding
public import Landau.Data.PhaseRegularity

/-!
# Theorem 1 in Mathlib's Fourier-defined H²

For (1.2) (`eq:data`), `SmallDatum.sobolev` gives a representative in
the order-two Bessel potential space with norm at most 2 C ε. For the
evolution of §4.1, `PhaseRegularity.sobolev` gives a continuous curve
in this same space including its value at time zero. The identities
`Realises.apply` and `Realises.unique` identify these representatives
unambiguously by their action on Schwartz test functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff SchwartzMap

namespace Landau

/-- The datum not only has classical square-integrable derivatives, but
also defines an element of the Fourier Sobolev space with a linear bound. -/
theorem SmallDatum.sobolev {ε C : ℝ} (h : SmallDatum ε C) :
    ∃ u : H2, Realises (fun q : Phase => datum ε q.1 q.2) u ∧ ‖u‖ ≤ 2 * C * ε := by
  let F := fun q : Phase => datum ε q.1 q.2
  have hF : ClassicalH2 F := ⟨h.2.2.1, fun j hj => (h.2.2.2 j hj).2.1⟩
  have hl (j : ℕ) (hj : j ≤ 2) : derivativeL2 j F ≤ C * ε := (h.2.2.2 j hj).2.2
  exact ⟨hF.element, hF.realises, hF.norm_element_le.trans
    ((add_le_add (hl 0 (by decide)) (hl 2 le_rfl)).trans_eq (by ring))⟩

/-- The datum (1.2) has a single numerical smallness constant in H²
and in each of the classical norms of Theorem 1. -/
theorem smallDatum_sobolev :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → SmallDatum ε C ∧
      ∃ u : H2, Realises (fun q : Phase => datum ε q.1 q.2) u ∧ ‖u‖ ≤ C * ε := by
  obtain ⟨A,hA,h⟩ := smallDatum_holds
  refine ⟨2 * A, by positivity, fun ε hε => ⟨?_, (h ε hε).sobolev⟩⟩
  exact (h ε hε).mono hε.le (by linarith only [hA])

namespace PhaseRegularity

variable {f : Gas} (hf : PhaseRegularity f)

/-- Classical H² regularity at one time. -/
theorem classical (hf : PhaseRegularity f) (t : Ico (0:ℝ) 1) :
    ClassicalH2 (fun z : Phase => f t z.1 z.2) :=
  ⟨(hf _ t.2).1, fun j hj => ((hf _ t.2).2 j hj).2.1⟩

/-- The canonical element of the Bessel potential space on each time slice. -/
def curve (t : Ico (0:ℝ) 1) : H2 := (hf.classical t).element

/-- Every member of the curve is the distribution of the corresponding slice. -/
theorem realises_curve (t : Ico (0:ℝ) 1) :
    Realises (fun z : Phase => f t z.1 z.2) (hf.curve t) := (hf.classical t).realises

/-- The classical derivative norm of a difference tends to zero along
the time interval, including at the initial endpoint. -/
theorem derivativeL2_tendsto (hf : PhaseRegularity f)
    (t : Ico (0:ℝ) 1) {j : ℕ} (hj : j ≤ 2) :
    Tendsto (fun r : Ico (0:ℝ) 1 => derivativeL2 j
      ((fun z : Phase => f r z.1 z.2) - (fun z : Phase => f t z.1 z.2))) (𝓝 t) (𝓝 0) := by
  have ht : Tendsto (fun r : Ico (0:ℝ) 1 => (r : ℝ)) (𝓝 t) (𝓝[Ico 0 1] (t:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      .of_forall fun r => r.2⟩
  have h₀ := Real.continuous_sqrt.continuousAt.tendsto.comp (((hf _ t.2).2 j hj).2.2.comp ht)
  rw [Real.sqrt_zero] at h₀
  refine h₀.congr' (.of_forall fun r => ?_)
  have h (s : Ico (0:ℝ) 1) : ContDiff ℝ (j : ℕ∞ω) (fun z : Phase => f s z.1 z.2) :=
    (hf _ s.2).1.of_le (by exact_mod_cast hj)
  simp only [derivativeL2, Function.comp_def, iteratedFDeriv_sub (h r) (h t), Pi.sub_apply]

/-- The canonical H² curve is continuous in Mathlib's Sobolev norm. -/
theorem continuous_curve : Continuous hf.curve := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h := (hf.derivativeL2_tendsto t (j := 0) (by decide)).add
    (hf.derivativeL2_tendsto t (j := 2) le_rfl)
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun r => (hf.realises_curve r).norm_sub_le
      (hf.realises_curve t) (hf.classical r) (hf.classical t))

/-- The time-continuity assertion of Theorem 1 in the bundled Bessel potential space. -/
theorem sobolev (hf : PhaseRegularity f) :
    ∃ u : Ico (0:ℝ) 1 → H2, Continuous u ∧
      ∀ t : Ico (0:ℝ) 1, Realises (fun q : Phase => f t q.1 q.2) (u t) :=
  ⟨hf.curve, hf.continuous_curve, hf.realises_curve⟩

end PhaseRegularity

/-- The moving estimates provide an actual H²-valued continuous trajectory
of the physical solution, starting from the prescribed datum. -/
theorem Controlled.sobolev {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) :
    ∃ u : Ico (0:ℝ) 1 → H2, Continuous u ∧
      (∀ t : Ico (0:ℝ) 1, Realises (fun q : Phase => physical ε g t q.1 q.2) (u t)) ∧
      Realises (fun q : Phase => datum ε q.1 q.2) (u ⟨0, le_rfl, zero_lt_one⟩) := by
  obtain ⟨u,hu,h⟩ := hg.phaseRegularity.sobolev
  refine ⟨u,hu,h,?_⟩
  simpa only [hg.datum_eq] using h ⟨0, le_rfl, zero_lt_one⟩

end Landau
