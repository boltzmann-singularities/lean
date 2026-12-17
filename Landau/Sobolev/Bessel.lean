module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Order-two Bessel potentials of classical L² functions

For the H² assertion of Theorem 1 (`theo:main`), we use Mathlib's
Fourier definition of the Sobolev space. At order two the defining
Bessel potential is the identity minus (2π)⁻² times the distributional
Laplacian. We identify a classical directional derivative with its
distributional counterpart by integration by parts against Schwartz
functions. All products in that calculation belong to L¹ by Hölder.
-/

@[expose] public section
noncomputable section

open MeasureTheory TemperedDistribution FourierTransform
open scoped Real SchwartzMap LineDeriv Laplacian

namespace Landau.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem multiplier_add {a b : E → ℂ} (ha : a.HasTemperateGrowth)
    (hb : b.HasTemperateGrowth) (u : 𝓢'(E, ℂ)) :
    fourierMultiplierCLM ℂ (a + b) u =
      fourierMultiplierCLM ℂ a u + fourierMultiplierCLM ℂ b u := by
  simp only [fourierMultiplierCLM_apply, smulLeftCLM_add ha hb, add_apply,
    FourierTransform.fourierInv_add]

/-- Mathlib normalises the Fourier derivative by a factor 2π. At order two
the multiplier is consequently I − (2π)⁻² Δ. -/
theorem besselPotential_two (u : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 u = u - ((2 * π) ^ 2)⁻¹ • (Δ u) := by
  have he : (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2))) =
      (fun _ : E => (1 : ℂ)) + (fun x => Complex.ofReal (‖x‖ ^ 2)) := by
    funext x
    norm_num [Pi.add_apply]
  have hp : (2 * π) ^ 2 ≠ (0 : ℝ) := by positivity
  rw [besselPotential, he, multiplier_add (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_const, laplacian_eq_fourierMultiplierCLM, smul_smul,
    mul_neg, inv_mul_cancel₀ hp]
  simp

/-- The actual norm on complex L² is the square root of the integral of the
pointwise squared norm. -/
theorem norm_toL2 {f : E → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  have h : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The distribution attached to an actual L² function integrates that
function against every Schwartz test. -/
theorem distribution_apply {f : E → ℂ} (hf : MemLp f 2) (φ : 𝓢(E, ℂ)) :
    (hf.toLp f : 𝓢'(E, ℂ)) φ = ∫ x, φ x * f x := by
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- An L² classical directional derivative represents the weak derivative
of the same distribution. This uses no compact support assumption. -/
theorem lineDeriv_distribution {f g : E → ℂ} (m : E)
    (hf : MemLp f 2) (hg : MemLp g 2) (hd : Differentiable ℝ f)
    (he : ∀ x, fderiv ℝ f x m = g x) :
    ∂_{m} (hf.toLp f : 𝓢'(E, ℂ)) = (hg.toLp g : 𝓢'(E, ℂ)) := by
  ext φ
  have h₁ := ((∂_{m} φ).memLp 2 volume).integrable_mul hf
  have h₂ := (φ.memLp 2 volume).integrable_mul hg
  have h₃ := (φ.memLp 2 volume).integrable_mul hf
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := φ) (g := f) (v := m) h₁
    (by simp only [he]; exact h₂) h₃ (fun _ _ => φ.differentiableAt) (fun x _ => hd x)
  rw [lineDerivOp_apply_apply, distribution_apply hf, distribution_apply hg]
  simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, neg_mul, integral_neg]
  simpa only [he] using hi.symm

end Landau.Sobolev
