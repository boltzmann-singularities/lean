module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Weight
public import BoltzmannBlowup.Fluid.Pulse.Observable

/-!
# Spatial integrability of the cutoff error

In the signed contribution to `eq:free` we use the normalized velocity
w = z / K. Its range is bounded, and the free transport is a translation
in y at each fixed w. Only the L¹ estimate pays for the longitudinal
length K. The same lemma applies to the integrand and to its derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

/-- Volume of the fixed velocity ball in normalized variables. -/
def windowMass : ℝ :=
  ((volume : Measure Vel).restrict (Metric.closedBall (0:Vel) 4)).real univ

/-- Nonnegativity of the velocity factor. -/
theorem windowMass_nonneg : 0 ≤ windowMass := ENNReal.toReal_nonneg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Vel → Vel → E} {K A s : ℝ}

/-- Integral of one velocity slice after free transport. -/
theorem slice_bound (hf : Sample f) (hK : 0 < K) (ha : 0 ≤ A)
    (hb : ∀ y w, ‖f y w‖ ≤ A * weight K (K • w) (y + s • (K • w))) (w : Vel) :
    Integrable (fun y => f y w) ∧ (∫ y, ‖f y w‖) ≤ A * (weightMass * K) := by
  obtain ⟨hi,h⟩ := weight_integral hK (K • w)
  have hm := (hi.comp_add_right (s • (K • w))).const_mul A
  have hs : Integrable (fun y => f y w) :=
    hm.mono' (hf.slice w).continuous.aestronglyMeasurable (.of_forall fun y => hb y w)
  refine ⟨hs,(integral_mono hs.norm hm (fun y => hb y w)).trans ?_⟩
  rw [integral_const_mul,integral_add_right_eq_self]
  exact mul_le_mul_of_nonneg_left h ha

/-- Uniform L¹ and L∞ estimates for the velocity average. -/
theorem average_bounds (hf : Sample f) (hK : 0 < K) (ha : 0 ≤ A)
    (hb : ∀ y w, ‖f y w‖ ≤ A * weight K (K • w) (y + s • (K • w))) :
    Integrable (average f) ∧
      (∫ y, ‖average f y‖) ≤ windowMass * A * (weightMass * K) ∧
      ∀ y, ‖average f y‖ ≤ windowMass * A := by
  let μ := (volume : Measure Vel).restrict (Metric.closedBall (0:Vel) 4)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hs := slice_bound hf hK ha hb
  have hm := hf.smooth.continuous.stronglyMeasurable
  have hj : Integrable (fun w => ∫ y, ‖f y w‖) μ := by
    refine Integrable.of_bound hm.norm.integral_prod_left'.aestronglyMeasurable
      (A * (weightMass * K)) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact (hs w).2
  have hi : Integrable (Function.uncurry f) (volume.prod μ) :=
    (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨.of_forall fun w => (hs w).1,hj⟩
  rw [hf.average_eq]
  refine ⟨hi.integral_prod_left,?_,fun y => ?_⟩
  · refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
      (fun y => norm_integral_le_integral_norm _)).trans ?_
    rw [← integral_prod _ hi.norm,integral_prod_symm _ hi.norm]
    refine (integral_mono hj (integrable_const _) (fun w => (hs w).2)).trans_eq ?_
    rw [integral_const,smul_eq_mul,← mul_assoc]
    rfl
  · have h (w : Vel) : ‖f y w‖ ≤ A :=
      (hb y w).trans (mul_le_of_le_one_right ha (weight_le_one _ _ _))
    refine (norm_integral_le_of_norm_le (integrable_const (μ := μ) A)
      (.of_forall h)).trans_eq ?_
    rw [integral_const,smul_eq_mul]
    rfl

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
