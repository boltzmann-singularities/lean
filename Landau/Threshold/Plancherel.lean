module

public import Landau.Threshold.Fourier
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The second-order homogeneous seminorm

For a Schwartz section, the Fourier multiplier of the Laplacian and
Plancherel give the L² integral defining the homogeneous seminorm at
the endpoint σ = 2. A trace estimate controls this by the norm of the
second Fréchet derivative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real FourierTransform Laplacian
open scoped SchwartzMap
namespace Landau.Threshold

/-- The Fourier multiplier identity with the normalisation of this development. -/
theorem fourier_laplacian_norm (f : 𝓢(Vel, ℂ)) (ξ : Vel) :
    ‖𝓕 (Δ f) ξ‖ = (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 f ξ‖) := by
  have hg : (fun x : Vel => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_smul, fourier_fourierInv_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul, norm_neg,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- The squared homogeneous density at order two. -/
theorem homSquare_two (f : 𝓢(Vel, ℂ)) (ξ : Vel) :
    homSquare 2 f ξ = ((2 * π) ^ 4)⁻¹ * ‖𝓕 (Δ f) ξ‖ ^ 2 := by
  rw [fourier_laplacian_norm, homSquare, weightedHat, Real.rpow_two, ← SchwartzMap.fourier_coe]
  have hπ := Real.pi_pos
  field_simp

/-- The second-order trace has at most three times the Hessian operator norm. -/
theorem laplacian_norm_le (f : 𝓢(Vel, ℂ)) (x : Vel) :
    ‖Δ f x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 (f : Vel → ℂ) x‖ := by
  let b := stdOrthonormalBasis ℝ Vel
  rw [SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin (Module.finrank ℝ Vel)) :
      ‖iteratedFDeriv ℝ 2 (f : Vel → ℂ) x ![b i, b i]‖ ≤
        ‖iteratedFDeriv ℝ 2 (f : Vel → ℂ) x‖ := by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
    simp [Fin.prod_univ_two, OrthonormalBasis.norm_eq_one]
  simpa [Vel] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

/-- The endpoint integral on a Schwartz section equals the spatial L² norm of
the Laplacian multiplied by (2π)⁻⁴. -/
theorem endpoint_section (f : 𝓢(Vel, ℂ)) :
    Integrable (homSquare 2 f) ∧
      (∫ ξ, homSquare 2 f ξ) = ((2 * π) ^ 4)⁻¹ * ∫ x, ‖Δ f x‖ ^ 2 := by
  have hi := ((𝓕 (Δ f)).memLp 2).norm.integrable_sq
  rw [funext (homSquare_two f)]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, SchwartzMap.integral_norm_sq_fourier]

end Landau.Threshold
