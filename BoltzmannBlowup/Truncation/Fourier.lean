module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Phase.Fourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The velocity Gaussian as an average of modulations

For the multiplier assertion of §2.9 (`sec:schwartz`), Remark 3
(`rem:schwartz`, (1.6), `eq:truncation`), write the velocity cutoff
using the characteristic function of a standard Gaussian. Its Fourier
action is an average of translations in velocity frequency. Mathlib's
Fourier convention introduces the factor 2π in `gaussianShift`.

Main declarations `norm_gaussianShift_le` and `phaseFourier_velocity_gaussian`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real ProbabilityTheory
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

/-- Translation of the velocity frequency in the Gaussian average. -/
def gaussianShift (R : ℝ) (u : Vel) : Vel := (Real.sqrt 2 / R / (2 * π)) • u

/-- For R ≥ 2 the translation is no larger than the Gaussian variable. -/
theorem norm_gaussianShift_le {R : ℝ} (hR : 2 ≤ R) (u : Vel) :
    ‖gaussianShift R u‖ ≤ ‖u‖ := by
  have hR' : 0 < R := by linarith
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h : Real.sqrt 2 / R ≤ 1 := (div_le_one hR').mpr (hs.trans hR)
  rw [gaussianShift, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr
    (by linarith only [h, Real.pi_gt_three]))

private theorem gaussian_character (R : ℝ) (v : Vel) :
    (∫ u : Vel, (fourierChar ⟪v, gaussianShift R u⟫ : ℂ) ∂stdGaussian Vel) =
      (Real.exp (-(‖v‖ ^ 2) / R ^ 2) : ℂ) := by
  have he (u : Vel) :
      2 * π * ⟪v, gaussianShift R u⟫ = ⟪u, (Real.sqrt 2 / R) • v⟫ := by
    rw [gaussianShift, real_inner_smul_right, real_inner_smul_right, real_inner_comm u v,
      ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hq : -(‖(Real.sqrt 2 / R) • v‖ ^ 2) / 2 = -(‖v‖ ^ 2) / R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp only [fourierChar_apply, he]
  rw [← charFun_apply, charFun_stdGaussian, ← hq, Complex.ofReal_exp]
  push_cast
  rfl

private theorem fourier_shift_average {F : Vel → ℂ} (hm : Measurable F)
    (hi : Integrable F) (R : ℝ) (η : Vel) :
    (∫ u : Vel, 𝓕 F (η - gaussianShift R u) ∂stdGaussian Vel) =
    𝓕 (fun v : Vel => (Real.exp (-(‖v‖ ^ 2) / R ^ 2) : ℂ) * F v) η := by
  let H (u v : Vel) := fourierChar (-⟪v, η - gaussianShift R u⟫) • F v
  have hmH : Measurable (Function.uncurry H) := by
    simp only [H, gaussianShift, Circle.smul_def, smul_eq_mul, fourierChar_apply]
    fun_prop
  have hiH : Integrable (Function.uncurry H) ((stdGaussian Vel).prod volume) := by
    refine (hi.norm.comp_snd _).mono' hmH.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, H, Circle.norm_smul, le_refl]
  have hH (u v : Vel) : H u v =
      (fourierChar (-⟪v, η⟫) : ℂ) * ((fourierChar ⟪v, gaussianShift R u⟫ : ℂ) * F v) := by
    unfold H
    rw [inner_sub_right, neg_sub, sub_eq_add_neg, add_comm ⟪v, gaussianShift R u⟫,
      AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul, mul_assoc]
  simp only [Real.fourier_eq]
  rw [integral_integral_swap (f := H) hiH]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [hH, integral_const_mul, integral_mul_const, gaussian_character,
    Circle.smul_def, smul_eq_mul]

/-- The phase Fourier transform of the velocity-truncated function, as a
Gaussian average of translates of the original transform. -/
theorem phaseFourier_velocity_gaussian {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hi : Integrable f (volume.prod volume)) (R : ℝ) (p : Vel × Vel) :
    phaseFourier (fun z => (Real.exp (-(bracket z.2 ^ 2) / R ^ 2) : ℂ) * f z) p =
      (Real.exp (-1 / R ^ 2) : ℂ) *
        ∫ u : Vel, phaseFourier f (p - (0, gaussianShift R u)) ∂stdGaussian Vel := by
  let F := fun v : Vel => spatialTransform f (p.1, v)
  have hmF : Measurable F :=
    (spatialTransform_measurable hm).comp (measurable_const.prodMk measurable_id)
  have hs (v : Vel) :
      spatialTransform (fun z => (Real.exp (-(bracket z.2 ^ 2) / R ^ 2) : ℂ) * f z) (p.1, v) =
      (Real.exp (-1 / R ^ 2) : ℂ) * ((Real.exp (-(‖v‖ ^ 2) / R ^ 2) : ℂ) * F v) := by
    have he : -(bracket v ^ 2) / R ^ 2 = -1 / R ^ 2 + -(‖v‖ ^ 2) / R ^ 2 := by
      rw [bracket_sq, neg_add, add_div]
    simp only [spatialTransform, he, Real.exp_add, Complex.ofReal_mul, F, ← mul_assoc]
    exact congrFun (VectorFourier.fourierIntegral_const_smul fourierChar volume
      (innerₗ Vel) (fun x => f (x, v)) ((Real.exp (-1 / R ^ 2) : ℂ) *
        (Real.exp (-(‖v‖ ^ 2) / R ^ 2) : ℂ))) p.1
  have he (u : Vel) : phaseFourier f (p - (0, gaussianShift R u)) =
      𝓕 F (p.2 - gaussianShift R u) := by
    simp only [phaseFourier, F, Prod.fst_sub, Prod.snd_sub, sub_zero]
  simp only [he]
  rw [fourier_shift_average hmF (spatial_transform_integrable hm hi p.1) R, phaseFourier]
  simp only [hs]
  exact congrFun (VectorFourier.fourierIntegral_const_smul fourierChar volume
    (innerₗ Vel) (fun v => (Real.exp (-(‖v‖ ^ 2) / R ^ 2) : ℂ) * F v)
    (Real.exp (-1 / R ^ 2) : ℂ)) p.2

end BoltzmannBlowup
