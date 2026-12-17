module

public import Landau.Sobolev.Bessel
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The pointwise Fourier transform in an isotropic Sobolev norm

The exponent threshold in Remark 2 (`rem:threshold`) uses the integral
Fourier transform on spatial sections. Mathlib's Sobolev norm acts on
tempered distributions. We identify the two Fourier conventions on
integrable fields by duality with Schwartz tests. On L¹ ∩ L² this also
gives the pointwise Plancherel identity needed for a second transform
in the velocity variable.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ContDiff Real SchwartzMap

namespace Landau.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If the distribution of an L² element is represented by a continuous
function on all Schwartz tests, the two agree almost everywhere. -/
theorem ae_eq_of_schwartz_integrals {f : E → ℂ} (hf : Continuous f)
    {u : Lp ℂ 2 (volume : Measure E)}
    (h : ∀ φ : 𝓢(E, ℂ), (u : 𝓢'(E, ℂ)) φ = ∫ x, φ x * f x) :
    ⇑u =ᵐ[volume] f := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp u).locallyIntegrable (by norm_num))
    hf.locallyIntegrable
  intro g hg hgc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa [Complex.real_smul] using h (hc.toSchwartzMap hd)

/-- On an integrable function the Fourier transform of its tempered
distribution acts by integration of the pointwise Fourier transform. -/
theorem fourier_apply_of_integral {f : E → ℂ} (hf : Integrable f) {u : 𝓢'(E, ℂ)}
    (hu : ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x * f x) (φ : 𝓢(E, ℂ)) :
    𝓕 u φ = ∫ x, φ x * 𝓕 f x := by
  rw [TemperedDistribution.fourier_apply, hu, SchwartzMap.fourier_coe]
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner φ.integrable hf

private theorem continuous_hat {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- The pointwise and L² Fourier transforms agree for data in L¹ ∩ L². -/
theorem fourier_ae {f : E → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_schwartz_integrals (continuous_hat hf) (fun φ => ?_)
  rw [← Lp.fourier_toTemperedDistribution_eq]
  exact fourier_apply_of_integral hf (distribution_apply h₂) φ

/-- Plancherel for the ordinary integral transform of a field in L¹ ∩ L². -/
theorem integral_fourier_sq {f : E → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have he := fourier_ae hf h₂
  have hm : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E))).ae_eq he
  have heq : 𝓕 (h₂.toLp f) = hm.toLp (𝓕 f) := Lp.ext (he.trans hm.coeFn_toLp.symm)
  have hi := hm.norm.integrable_sq
  have h := Lp.norm_fourier_eq (h₂.toLp f)
  rw [heq, norm_toL2 hm, norm_toL2 h₂] at h
  exact ⟨hi, Real.sqrt_inj (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) |>.mp h⟩

/-- A Sobolev bound on an integrable field implies square integrability
of its pointwise Fourier transform with the Bessel multiplier. -/
theorem integrable_bessel_fourier_sq {f : E → ℂ} (hf : Integrable f)
    {u : 𝓢'(E, ℂ)} (hu : ∀ φ : 𝓢(E, ℂ), u φ = ∫ x, φ x * f x)
    {σ : ℝ} (hσ : u.MemSobolev σ 2) :
    Integrable (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) * ‖𝓕 f ξ‖) ^ 2) := by
  let w : E → ℂ := fun x => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (σ / 2))
  have hw : w.HasTemperateGrowth := by unfold w; fun_prop
  obtain ⟨v,hv⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.mp hσ
  have he : ⇑v =ᵐ[volume] (fun x => w x * 𝓕 f x) := by
    refine ae_eq_of_schwartz_integrals (hw.1.continuous.mul (continuous_hat hf)) ?_
    intro φ
    rw [← hv, smulLeftCLM_apply_apply, fourier_apply_of_integral hf hu]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change SchwartzMap.smulLeftCLM ℂ w φ x * 𝓕 f x = φ x * (w x * 𝓕 f x)
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul, mul_comm (w x), mul_assoc]
  have hm := (Lp.memLp v).ae_eq he
  refine hm.norm.integrable_sq.congr (ae_of_all _ fun ξ => ?_)
  dsimp only [w]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end Landau.Sobolev
