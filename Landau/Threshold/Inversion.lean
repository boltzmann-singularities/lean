module

public import Landau.Conventions
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Almost-everywhere Fourier inversion for the exponent threshold

Remark `rem:threshold` concerns integrable spatial sections without a
continuity assumption. Test the inverse transform against smooth compactly
supported functions, use Fourier inversion on Schwartz functions and
identify the two locally integrable functions almost everywhere. This
allows an essential supremum on the original section.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real FourierTransform
open scoped ContDiff SchwartzMap ENNReal
namespace Landau.Threshold

variable {f g : Vel → ℂ}

/-- Continuity of the Fourier transform of an integrable section. -/
theorem continuous_fourier (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- Continuity of the inverse Fourier transform of an integrable function. -/
theorem continuous_fourierInv (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  rw [show 𝓕⁻ f = fun x => 𝓕 f (-x) from funext (fourierInv_eq_fourier_neg f)]
  exact (continuous_fourier hf).comp continuous_neg

private theorem pair_fourier (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have he : (innerₗ Vel).flip = innerₗ Vel := by
    ext x y
    exact real_inner_comm x y
  simpa only [smul_eq_mul, he] using!
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Vel)
      continuous_fourierChar continuous_inner hf hg

private theorem pair_fourierInv (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕⁻ f ξ * g ξ) = ∫ x, f x * 𝓕⁻ g x := by
  have he : (-innerₗ Vel).flip = -innerₗ Vel := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  simpa only [smul_eq_mul, he] using!
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ Vel)
      continuous_fourierChar continuous_inner.neg hf hg

/-- Inversion as an almost-everywhere equality, even for a discontinuous
representative of an integrable function. -/
theorem inversion_ae (hf : Integrable f) (ht : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq (continuous_fourierInv ht).locallyIntegrable
    hf.locallyIntegrable ?_
  intro φ hφ hk
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hk.comp_left rfl
  have hgd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hg.toSchwartzMap hgd
  have hψ : Integrable (𝓕⁻ (ψ : Vel → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ ψ).integrable
  have hi : 𝓕 (𝓕⁻ (ψ : Vel → ℂ)) = ψ := by
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  calc
    _ = ∫ x, 𝓕⁻ (𝓕 f) x * ψ x := by
      simp only [Complex.real_smul]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    _ = ∫ ξ, 𝓕 f ξ * 𝓕⁻ (ψ : Vel → ℂ) ξ := pair_fourierInv ht ψ.integrable
    _ = ∫ x, f x * ψ x := by rw [pair_fourier hf hψ, hi]
    _ = _ := by
      simp only [Complex.real_smul]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- Estimate the actual essential supremum from the Fourier L¹ norm. -/
theorem essSup_le_fourier (hf : Integrable f) (ht : Integrable (𝓕 f)) :
    essSup (fun x => ‖f x‖ₑ) volume ≤ ENNReal.ofReal (∫ ξ, ‖𝓕 f ξ‖) := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [inversion_ae hf ht] with x hx
  rw [← hx, fourierInv_eq_fourier_neg, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_fourier_le_integral_norm _ _)

end Landau.Threshold
