module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Kernel
public import BoltzmannBlowup.Fluid.Pulse.Slope

/-!
# Spatial variation after pairing the Gaussian correction

In `eq:free` both the value and the derivative of the paired integrand
enjoy the same minimum of the crude bound and the bound with one power
of the inverse total width. Differentiation of the transverse function
does not change the algebraic decay.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse Lift

private def axisMap (w : Vel) : Vel →L[ℝ] ℝ :=
  ‖w‖⁻¹ • innerSL ℝ w

private theorem axisMap_eq (w y : Vel) : axisMap w y = GaussianPulse.axial w y := by
  rw [axisMap, smul_apply, smul_eq_mul, innerSL_apply_apply,
    GaussianPulse.axial, div_eq_inv_mul, real_inner_comm y w]

private theorem axisMap_norm (w : Vel) : ‖axisMap w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [axisMap_eq, one_mul, Real.norm_eq_abs]
  exact axial_bound _ _

private def transverseMap (w : Vel) : Vel →L[ℝ] Vel :=
  ContinuousLinearMap.id ℝ Vel - ((‖w‖^2)⁻¹ • innerSL ℝ w).smulRight w

private theorem transverseMap_eq (w y : Vel) : transverseMap w y = transverse w y := by
  rw [transverseMap, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, transverse, div_eq_inv_mul, real_inner_comm y w]

private theorem transverseMap_norm (w : Vel) : ‖transverseMap w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [transverseMap_eq, one_mul]
  exact transverse_le _ _

private theorem transverse_slope (n : ℕ) (w y : Vel) :
    ‖fderiv ℝ (fun x => factor (radius n) (transverseMap w x)) y‖ ≤
      26 * ((1 + ‖transverseMap w y‖^2)^12)⁻¹ := by
  have hf := (factor_smooth (E := Vel) (radius n)).differentiable (by simp) (transverseMap w y)
  rw [show (fun x => factor (radius n) (transverseMap w x)) =
    factor (radius n) ∘ transverseMap w by rfl,
    (hf.hasFDerivAt.comp y (transverseMap w).hasFDerivAt).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (transverseMap_norm w)).trans ?_)
  exact factor_slope (radius_pos n).le (radius_le_one n) _

private def delta (n : ℕ) (L : ℝ) (w y : Vel) : ℝ :=
  line n (L * ‖w‖ + axisMap w y) - line n (L * ‖w‖ - axisMap w y)

private theorem delta_smooth (n : ℕ) (L : ℝ) (w : Vel) : ContDiff ℝ ∞ (delta n L w) :=
  ((line_smooth n).comp (contDiff_const.add (axisMap w).contDiff)).sub
    ((line_smooth n).comp (contDiff_const.sub (axisMap w).contDiff))

private theorem delta_bound {L : ℝ} {w : Vel} (hL : 0 ≤ L) (hw : 1/2 ≤ ‖w‖)
    (n : ℕ) (y : Vel) : |delta n L w y| ≤ 208 * gain n L (bracket y) := by
  rw [delta, axisMap_eq]
  exact line_difference n hL (by linarith only [mul_le_mul_of_nonneg_left hw hL])
    ((axial_bound w y).trans (norm_le_bracket y))

private theorem delta_slope {L : ℝ} {w : Vel} (hL : 0 ≤ L) (hw : 1/2 ≤ ‖w‖)
    (n : ℕ) (y : Vel) :
    ‖fderiv ℝ (delta n L w) y‖ ≤ 208 * gain n L (bracket y) := by
  let m := L * ‖w‖
  let a := axisMap w
  have hm : L/2 ≤ m := by unfold m; linarith only [mul_le_mul_of_nonneg_left hw hL]
  have ha : |a y| ≤ bracket y := by
    unfold a
    rw [axisMap_eq]
    exact (axial_bound w y).trans (norm_le_bracket y)
  have hp := ((line_smooth n).differentiable (by simp) (m + a y)).hasFDerivAt.comp y
    (a.hasFDerivAt.const_add m)
  have hq := ((line_smooth n).differentiable (by simp) (m - a y)).hasFDerivAt.comp y
    (a.hasFDerivAt.const_sub m)
  have he := (hp.sub hq).fderiv
  have h₁ := line_endpoint n hL (one_le_bracket y)
    (show L/2 - bracket y ≤ m + a y by linarith only [hm, (abs_le.mp ha).1])
  have h₂ := line_endpoint n hL (one_le_bracket y)
    (show L/2 - bracket y ≤ m - a y by linarith only [hm, (abs_le.mp ha).2])
  have hn : ‖a‖ ≤ 1 := axisMap_norm w
  have hn' : ‖-a‖ ≤ 1 := by rwa [norm_neg]
  change ‖fderiv ℝ ((line n ∘ (fun x => m + a x)) - (line n ∘ (fun x => m - a x))) y‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans h₁))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn').trans h₂))).trans_eq (by ring))

/-- Both terms of the spatial first jet have the paired gain and transverse decay. -/
theorem difference_bound {L : ℝ} {w : Vel} (hL : 0 ≤ L) (hw : 1/2 ≤ ‖w‖)
    (n : ℕ) (y : Vel) :
    |difference n L y w| ≤ 5616 * gain n L (bracket y) * ((1 + ‖transverse w y‖^2)^6)⁻¹ ∧
    ‖dy (difference n L) y w‖ ≤
      5616 * gain n L (bracket y) * ((1 + ‖transverse w y‖^2)^6)⁻¹ := by
  let a := gain n L (bracket y)
  let p := (1 + ‖transverse w y‖^2)
  have ha : 0 < a := gain_pos n hL (one_le_bracket y)
  have hp : 1 ≤ p := le_add_of_nonneg_right (sq_nonneg _)
  let f := fun x => factor (radius n) (transverseMap w x)
  let g := delta n L w
  have hf : DifferentiableAt ℝ f y :=
    ((factor_smooth _).comp (transverseMap w).contDiff).differentiable (by simp) _
  have hg : DifferentiableAt ℝ g y := (delta_smooth _ _ _).differentiable (by simp) _
  have hf₀ : |f y| ≤ (p^6)⁻¹ := by
    unfold f
    rw [transverseMap_eq]
    exact (factor_bound _ _).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hp (by norm_num : 6 ≤ 12)))
  have hf₁ : ‖fderiv ℝ f y‖ ≤ 26 * (p^6)⁻¹ := by
    refine (transverse_slope _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [transverseMap_eq]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by norm_num : 6 ≤ 12))
  have hg₀ : |g y| ≤ 208 * a := delta_bound hL hw _ _
  have hg₁ : ‖fderiv ℝ g y‖ ≤ 208 * a := delta_slope hL hw _ _
  have he : (fun x => difference n L x w) = fun x => ζ ‖w‖ * (f x * g x) := by
    funext x
    rw [difference_eq]
    simp only [f, g, delta, transverseMap_eq, axisMap_eq]
  constructor
  · rw [congrFun he y, abs_mul, abs_of_nonneg (ζ_nonneg _), abs_mul]
    refine (mul_le_of_le_one_left (by positivity) (ζ_le_one _)).trans ?_
    exact (mul_le_mul hf₀ hg₀ (abs_nonneg _) (by positivity)).trans
      (show (p^6)⁻¹ * (208 * a) ≤ 5616 * a * (p^6)⁻¹ by
        linarith only [show 0 ≤ a * (p^6)⁻¹ by positivity])
  rw [dy, he, fderiv_const_mul (hf.fun_mul hg)]
  change ‖ζ ‖w‖ • fderiv ℝ (fun x => f x * g x) y‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (ζ_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ζ_le_one _)).trans
    ((slope_mul hf hg).trans ?_)
  change _ ≤ 5616 * a * (p^6)⁻¹
  exact (add_le_add (mul_le_mul hf₀ hg₁ (norm_nonneg _) (by positivity))
    (mul_le_mul hg₀ hf₁ (norm_nonneg _) (by positivity))).trans_eq (by ring)

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
