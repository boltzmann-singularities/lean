module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Weight

/-!
# Quadratic Gaussian error and its first derivative

The factor in `eq:pulse` differs from one by at most r²‖y‖².
Differentiation costs at most 2r²‖y‖. Both bounds can be absorbed by
two of the six available powers of the longitudinal bracket.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

/-- Difference of the physical Gaussian from the uncut packet in scaled coordinates. -/
def increment (n : ℕ) (y : Vel) := gaussian n y - 1

private theorem increment_eq (n : ℕ) (y : Vel) :
    increment n y = Real.exp (-(radius n ^ 2 * ‖y‖^2)) - 1 := by
  rw [increment,gaussian,norm_smul_of_nonneg (show 0 ≤ radius n from sc_nonneg _ _),mul_pow]

/-- The Gaussian difference is smooth also at the origin. -/
theorem increment_smooth (n : ℕ) : ContDiff ℝ ∞ (increment n) := by
  rw [funext (increment_eq n)]
  have h : ContDiff ℝ ∞ (fun y : Vel => ‖y‖^2) := contDiff_id.norm_sq ℝ
  exact ((contDiff_const.mul h).neg.exp).sub contDiff_const

/-- The Gaussian difference vanishes quadratically. -/
theorem increment_le (n : ℕ) (y : Vel) :
    |increment n y| ≤ radius n ^ 2 * ‖y‖^2 := by
  rw [increment_eq,abs_of_nonpos (sub_nonpos.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
  linarith only [Real.add_one_le_exp (-(radius n ^ 2 * ‖y‖^2))]

/-- The spatial derivative vanishes linearly, with the same factor r². -/
theorem increment_slope (n : ℕ) (y : Vel) :
    ‖fderiv ℝ (increment n) y‖ ≤ 2 * radius n ^ 2 * ‖y‖ := by
  let g := fun t : ℝ => Real.exp (-(radius n ^ 2 * t)) - 1
  have hg : HasDerivAt g (Real.exp (-(radius n ^ 2 * ‖y‖^2)) * -(radius n ^ 2)) (‖y‖^2) := by
    simpa only [mul_one,Pi.neg_apply] using
      ((((hasDerivAt_id' (‖y‖^2)).const_mul (radius n ^ 2)).neg).exp.sub_const 1)
  have h : ‖innerSL ℝ y‖ ≤ ‖y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_inner_le_norm y)
  have hb : ‖2 • innerSL ℝ y‖ ≤ 2 * ‖y‖ := by
    rw [two_smul,two_mul]
    exact (norm_add_le _ _).trans (add_le_add h h)
  rw [show increment n = g ∘ (fun x : Vel => ‖x‖^2) from funext (increment_eq n),
    (hg.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv,norm_smul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg
    (Real.exp_pos _).le]
  have he := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity : 0 ≤ radius n ^ 2 * ‖y‖^2))
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) he)
    (by positivity : 0 ≤ 2 * ‖y‖)).trans_eq (by ring)

/-- Common bound for both terms of the first jet in scaled coordinates. -/
def budget (n : ℕ) (K : ℝ) (y : Vel) :=
  2 * radius n ^ 2 * K^2 * bracket (K⁻¹ • y)^2

/-- Pointwise control of the Gaussian at scale K. -/
theorem increment_bounds (n : ℕ) {K : ℝ} (hK : 1 ≤ K) (y : Vel) :
    |increment n y| ≤ budget n K y ∧ ‖fderiv ℝ (increment n) y‖ ≤ budget n K y := by
  have hk := zero_lt_one.trans_le hK
  have hy : ‖y‖ ≤ K * bracket (K⁻¹ • y) := by
    have h := mul_le_mul_of_nonneg_left (norm_le_bracket (K⁻¹ • y)) hk.le
    rwa [norm_smul_of_nonneg (inv_nonneg.mpr hk.le),mul_inv_cancel_left₀ hk.ne'] at h
  have hm := one_le_mul_of_one_le_of_one_le hK (one_le_bracket (K⁻¹ • y))
  rw [budget,mul_assoc (2 * radius n ^ 2),← mul_pow]
  constructor
  · refine (increment_le n y).trans ?_
    exact mul_le_mul (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hy _) (sq_nonneg _) (by positivity)
  · exact (increment_slope n y).trans (mul_le_mul_of_nonneg_left
      (hy.trans (le_self_pow₀ hm (by norm_num))) (by positivity))

/-- The decay factor from the packet bounds at L = 6. -/
def weightSix (K : ℝ) (z y : Vel) : ℝ :=
  bracket (transverse z y)^(-(6:ℝ)) * bracket (K⁻¹ • y)^(-(6:ℝ))

/-- The Gaussian budget consumes only two powers of the longitudinal bracket. -/
theorem absorb (n : ℕ) (K : ℝ) (z y : Vel) :
    budget n K y * weightSix K z y ≤ 2 * radius n ^ 2 * K^2 * weight K z y := by
  have hb := bracket_pos (K⁻¹ • y)
  have he : bracket (K⁻¹ • y)^2 * bracket (K⁻¹ • y)^(-(6:ℝ)) =
      bracket (K⁻¹ • y)^(-(4:ℝ)) := by
    rw [← Real.rpow_two,← Real.rpow_add hb]
    norm_num
  have ht : bracket (transverse z y)^(-(6:ℝ)) ≤ bracket (transverse z y)^(-(4:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by norm_num)
  rw [budget,weightSix,weight,mul_assoc (2 * _ * _),mul_left_comm (bracket _ ^ 2),he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (Real.rpow_nonneg hb.le _)) (by positivity)

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
