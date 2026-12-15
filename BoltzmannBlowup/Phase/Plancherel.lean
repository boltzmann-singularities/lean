module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Plancherel for classical Fourier integrals

In §2.1 it is useful to apply Plancherel separately to spatial and
velocity slices of the same absolutely integrable phase function.
We relate Mathlib's pointwise transform of an integrable function
to its isometric L² transform by testing on smooth compact supports.

§§2.1 and 2.5, Theorem 1 (`theo:main`). Main declarations `slice_fourier_continuous`,
`slice_fourier_ae` and `slice_plancherel`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real SchwartzMap
open scoped FourierTransform ContDiff

namespace BoltzmannBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of the pointwise transform on finite-dimensional Euclidean spaces. -/
theorem slice_fourier_continuous {f : E → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ E)
    continuous_fourierChar continuous_inner hf

private theorem slice_fourier_pair {f : E → ℂ} (hf : Integrable f) (g : 𝓢(E, ℂ)) :
    (∫ x, (𝓕 g) x • f x) = ∫ ξ, g ξ • 𝓕 f ξ := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ E) continuous_fourierChar continuous_inner g.integrable hf

/-- The L² transform has the classical transform as a representative on L¹ ∩ L². -/
theorem slice_fourier_ae {f : E → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ((𝓕 (h₂.toLp f) : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  let F := h₂.toLp f
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num))
    (slice_fourier_continuous hf).locallyIntegrable
  intro g gh gc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have h₂' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := h₁.toSchwartzMap h₂'
  have he : (∫ ξ, φ ξ • (𝓕 F) ξ) = ∫ x, (𝓕 φ) x • F x := by
    rw [← Lp.toTemperedDistribution_apply, ← Lp.toTemperedDistribution_apply,
      ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
  have hpair : (∫ ξ, φ ξ • (𝓕 F) ξ) = ∫ ξ, φ ξ • 𝓕 f ξ := by
    rw [he, ← slice_fourier_pair hf]
    refine integral_congr_ae ?_
    filter_upwards [h₂.coeFn_toLp] with x hx
    change (𝓕 φ) x • h₂.toLp f x = _
    rw [hx]
  simpa [F, φ] using hpair

/-- Classical Plancherel, including genuine integrability on the transform side. -/
theorem slice_plancherel {f : E → ℂ} (hf : Integrable f)
    (h₂ : Integrable (fun x => ‖f x‖ ^ 2)) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hL := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr h₂
  let F := hL.toLp f
  have hm : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 F)).ae_eq (slice_fourier_ae hf hL)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm, ?_⟩
  have hP : (∫ ξ, ‖(𝓕 F) ξ‖ ^ 2) = ∫ x, ‖F x‖ ^ 2 := by
    apply Complex.ofRealLI.injective
    have h := Lp.inner_fourier_eq F F
    rw [L2.inner_def, L2.inner_def] at h
    simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using h
  have hF : (F : E → ℂ) =ᵐ[volume] f := hL.coeFn_toLp
  have hG : ((𝓕 F : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 f := slice_fourier_ae hf hL
  exact (integral_congr_ae (hG.symm.mono fun _ h => congrArg (fun x : ℂ => ‖x‖ ^ 2) h)).trans
    (hP.trans (integral_congr_ae (hF.mono fun _ h => congrArg (fun x : ℂ => ‖x‖ ^ 2) h)))

end BoltzmannBlowup
