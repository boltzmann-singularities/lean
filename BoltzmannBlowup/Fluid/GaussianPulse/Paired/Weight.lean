module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale

/-!
# Axial and transverse Gaussian factors

For the pairing argument in §3.3 (`eq:free`), a Gaussian times an
inverse bracket has the same pointwise decay after differentiation.
The real line and the transverse plane use the same estimate, with
the axial Gaussian parameter $rB$ and the transverse parameter $r$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse Lift

variable {E : Type*} [NormedAddCommGroup E]

/-- A Gaussian multiplied by the bracket weight of exponent $-24$. -/
def factor (ρ : ℝ) (x : E) : ℝ :=
  Real.exp (-(ρ^2 * ‖x‖^2)) * ((1 + ‖x‖^2)^12)⁻¹

/-- The factor is everywhere smooth, including the origin. -/
theorem factor_smooth [InnerProductSpace ℝ E] (ρ : ℝ) : ContDiff ℝ ∞ (factor (E := E) ρ) := by
  have h : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_id.norm_sq ℝ
  exact ((contDiff_const.mul h).neg.exp).mul
    (((contDiff_const.add h).pow 12).inv (by intro x; dsimp; positivity))

/-- Removing the Gaussian leaves the algebraic weight. -/
theorem factor_bound (ρ : ℝ) (x : E) : |factor ρ x| ≤ ((1 + ‖x‖^2)^12)⁻¹ := by
  rw [factor, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by simp; positivity))

/-- Unit bound for either factor. -/
theorem factor_abs_le_one (ρ : ℝ) (x : E) : |factor ρ x| ≤ 1 :=
  (factor_bound ρ x).trans (inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))))

private def radial (ρ t : ℝ) : ℝ := Real.exp (-(ρ^2*t)) * ((1+t)^12)⁻¹

private theorem hasDeriv_radial (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (radial ρ) (-(ρ^2 + 12/(1+t)) * radial ρ t) t := by
  have h₁ := (((hasDerivAt_id' t).const_mul (ρ^2)).neg).exp
  have h₂ := (((hasDerivAt_id' t).const_add 1).pow 12).inv (by simp; positivity)
  convert! h₁.mul h₂ using 1
  simp only [radial, Pi.pow_apply, Pi.inv_apply, Pi.neg_apply, Nat.cast_ofNat]
  generalize h : 1 + t = v
  have hv : 0 < v := h ▸ (by positivity : (0:ℝ) < 1 + t)
  field_simp
  ring

private theorem gaussian_slope {ρ t : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ht : 0 ≤ t) :
    (ρ^2 + 12/(1+t^2)) * Real.exp (-(ρ^2*t^2)) * t ≤ 13 := by
  have h₁ : ρ * t ≤ Real.exp (ρ^2*t^2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (ρ*t-1)]
  have h₂ : ρ^2 * t * Real.exp (-(ρ^2*t^2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hρ hρ' (by norm_num : 2 ≠ 0)) ht).trans h₁
  have h₃ : 12/(1+t^2) * t * Real.exp (-(ρ^2*t^2)) ≤ 12 := by
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
    · exact neg_nonpos.mpr (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t-1)]
  linarith only [h₂,h₃]

/-- The gradient bound retains all twenty-four powers of bracket decay. -/
theorem factor_slope [InnerProductSpace ℝ E] {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (x : E) : ‖fderiv ℝ (factor ρ) x‖ ≤ 26 * ((1 + ‖x‖^2)^12)⁻¹ := by
  have hd := (hasDeriv_radial ρ (sq_nonneg ‖x‖)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    exact norm_inner_le_norm x y
  have hb : ‖2 • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
    rw [two_smul]
    exact (norm_add_le _ _).trans (by linarith only [h])
  change ‖fderiv ℝ (radial ρ ∘ fun y : E => ‖y‖^2) x‖ ≤ _
  rw [hd.fderiv, norm_smul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
  rw [radial, neg_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gaussian_slope hρ hρ' (norm_nonneg x)) (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ ((1 + ‖x‖^2)^12)⁻¹ by positivity) |>.trans_eq (by ring))

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
