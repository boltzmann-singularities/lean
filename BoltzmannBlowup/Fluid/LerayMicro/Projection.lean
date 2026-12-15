module

public import BoltzmannBlowup.Fluid.LerayMicro.Inputs
public import BoltzmannBlowup.Fluid.Spectral.Projection

/-!
# The microscopic energy and its local splitting

For the strong microscopic limit in Remark 4 (`sec:conclude`), the
orthogonal projection acts separately on velocity fibres. The
weight measuring concentration is independent of velocity and
therefore commutes with the projection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Component orthogonal to the five macroscopic modes. -/
def residual (H : Gas) : Gas := fun t x v => H t x v - Spectral.P (H t x) v

/-- Microscopic energy assigned to the low concentration fraction. -/
def low (ε τ : ℝ) (H : Gas) (p : ST × Vel) :=
  (1 - fraction ε τ H p.1) * field (residual H) p ^ 2

variable {H : Gas} {C U R ε τ : ℝ}

/-- Measurability of the microscopic component. -/
theorem Control.residual_meas (h : Control C H) : Measurable (field (residual H)) := by
  have hm (i : Fin 5) : Measurable (average (Spectral.basis i) H) :=
    (((Spectral.basis_continuous i).measurable.comp measurable_snd).mul h.meas).stronglyMeasurable
      |>.integral_prod_right'.measurable
  have hp : Measurable (fun p : ST × Vel => ∑ i, average (Spectral.basis i) H p.1 *
      Spectral.basis i p.2) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((hm i).comp measurable_fst).mul ((Spectral.basis_continuous i).measurable.comp measurable_snd)
  exact h.meas.sub hp

/-- Contraction on each integrable fibre. -/
theorem residual_density {z : ST} (hh : MemLp (H z.1 z.2) 2 volume) :
    density (residual H) z ≤ density H z :=
  (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq
    (Spectral.P_pythagoras hh)

/-- The square of the microscopic part is integrable on each slab. -/
theorem Control.residual_int (h : Control C H) (hU : 0 ≤ U) :
    Integrable (fun p => field (residual H) p ^ 2) (full U) := by
  refine (Moments.integrate_bounds (μ := slab U) (ν := volume) (h.residual_meas.pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (h.density_slab hU).1 ?_).1
  filter_upwards [h.fibres hU] with z hz
  exact ⟨(hz.memLp.sub (Spectral.P_memLp (H z.1 z.2))).integrable_sq,
    residual_density (H := H) (z := z) hz.memLp⟩

/-- Positivity of the low part of the energy. -/
theorem low_nonneg (hτ : 0 < τ) (ε : ℝ) (H : Gas) (p : ST × Vel) :
    0 ≤ low ε τ H p :=
  mul_nonneg (sub_nonneg.mpr (fraction_bounds hτ ε H p.1).2.1) (sq_nonneg _)

/-- Integrability of the weighted microscopic energy. -/
theorem Control.low_int (h : Control C H) (hU : 0 ≤ U) (hτ : 0 < τ) (ε : ℝ) :
    Integrable (low ε τ H) (full U) := by
  have hm : Measurable (low ε τ H) :=
    (measurable_const.sub ((h.fraction_meas _ _).comp measurable_fst)).mul
      (h.residual_meas.pow_const 2)
  refine (h.residual_int hU).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (low_nonneg hτ ..)]
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (fraction_bounds hτ ε H p.1).1)

/-- Integrated splitting on a single fibre. -/
theorem residual_split {z : ST} (hh : MemLp (H z.1 z.2) 2 volume)
    (hτ : 0 < τ) (ε : ℝ) :
    density (residual H) z ≤
      (∫ v, low ε τ H (z,v)) + (∫ v, high ε τ H (z,v)) := by
  have he := mul_le_mul_of_nonneg_left (residual_density hh) (fraction_bounds hτ ε H z).1
  simp only [low,high,integral_const_mul]
  change density (residual H) z ≤ (1 - fraction ε τ H z) * density (residual H) z +
    fraction ε τ H z * density H z
  linarith only [he]

/-- The local microscopic error is bounded by the global low part and
the local high part of the total energy. -/
theorem Control.split (h : Control C H) (hU : 0 ≤ U) (hτ : 0 < τ) (ε R : ℝ) :
    (∫ p, field (residual H) p ^ 2 ∂cylinder U R) ≤
      (∫ p, low ε τ H p ∂full (U+1)) + ∫ p, high ε τ H p ∂cylinder U R := by
  have hle := (cylinder_le U R).trans (full_mono (show U ≤ U+1 from
    le_add_of_nonneg_right zero_le_one))
  have hi := (h.residual_int hU).mono_measure (cylinder_le U R)
  have hj := h.low_int (add_nonneg hU zero_le_one) hτ ε
  have hk := hj.mono_measure hle
  have hm := (h.high_int hτ ε hU).mono_measure (cylinder_le U R)
  refine le_trans ?_ (add_le_add
    (integral_mono_measure hle (ae_of_all _ (low_nonneg hτ ε H)) hj) le_rfl)
  rw [integral_prod _ hi,integral_prod _ hk,integral_prod _ hm,
    ← integral_add hk.integral_prod_left hm.integral_prod_left]
  refine integral_mono_ae hi.integral_prod_left (hk.integral_prod_left.add hm.integral_prod_left) ?_
  have hb : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  filter_upwards [ae_mono hb (h.fibres hU)] with z hz
  exact residual_split hz.memLp hτ ε

end BoltzmannBlowup.Fluid.LerayMicro
