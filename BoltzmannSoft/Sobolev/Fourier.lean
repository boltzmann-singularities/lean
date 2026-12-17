module

public import BoltzmannSoft.Sobolev.Multiplier
public import BoltzmannSoft.Spatial.MVT
public import BoltzmannSoft.Phase.Plancherel
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Spatial finite differences by Fourier inversion

Section 2.6. For Theorem 1 (`eq:sob`, (1.4)), `spatial_difference_fourier_bound`
bounds the m-th difference at any point by h^η times the H^s norm.
Only integrability and continuity of the spatial slice and finiteness of
its stated Fourier energy are required.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft

/-- Inverse Fourier integrand with the multiplier of the n-th spatial difference. -/
private def inverseWave (F : Vel → ℂ) (x y : Vel) (n : ℕ) (ξ : Vel) : ℂ :=
  (fourierChar ⟪ξ, x⟫ : ℂ) * stepMultiplier y ξ ^ n * F ξ

private theorem norm_inverseWave (F : Vel → ℂ) (x y : Vel) (n : ℕ) (ξ : Vel) :
    ‖inverseWave F x y n ξ‖ = ‖stepMultiplier y ξ‖ ^ n * ‖F ξ‖ := by
  simp only [inverseWave, norm_mul, Circle.norm_coe, one_mul, norm_pow]

private theorem integrable_inverseWave {F : Vel → ℂ} (hm : Measurable F) (hi : Integrable F)
    (x y : Vel) (n : ℕ) : Integrable (inverseWave F x y n) := by
  have hw : Measurable (inverseWave F x y n) := by
    unfold inverseWave stepMultiplier
    simp only [fourierChar_apply]
    fun_prop
  refine (hi.norm.const_mul ((2 : ℝ) ^ n)).mono' hw.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_inverseWave]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (stepMultiplier_le_two y ξ) n) (norm_nonneg _)

private theorem axisDelta_fourier {g : Vel → ℝ} (hg : Continuous g) (hi : Integrable g)
    (hF : Integrable (𝓕 (fun x => (g x : ℂ)))) (h : ℝ) (n : ℕ) (x : Vel) (r : ℝ) :
    (axisDelta h (fun a => g (EuclideanSpace.single (0 : Fin 3) a + x)) n r : ℂ) =
      ∫ ξ, inverseWave (𝓕 (fun z => (g z : ℂ))) (EuclideanSpace.single (0 : Fin 3) r + x)
        (EuclideanSpace.single (0 : Fin 3) h) n ξ := by
  have hgc : Continuous (fun z => (g z : ℂ)) := by fun_prop
  have hic : Integrable (fun z => (g z : ℂ)) := hi.ofReal
  have hFm := (slice_fourier_continuous hic).measurable
  induction n generalizing r with
  | zero =>
    have he := hic.fourierInv_fourier_eq hF
      (hgc.continuousAt (x := EuclideanSpace.single (0 : Fin 3) r + x))
    simpa only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, axisDelta,
      inverseWave, pow_zero, mul_one] using he.symm
  | succ n ih =>
    rw [axisDelta, Complex.ofReal_sub, ih (r + h), ih r,
      ← integral_sub (integrable_inverseWave hFm hF _ _ _)
        (integrable_inverseWave hFm hF _ _ _)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have he : (EuclideanSpace.single (0 : Fin 3) (r + h) : Vel) + x =
        EuclideanSpace.single (0 : Fin 3) r + x + EuclideanSpace.single (0 : Fin 3) h := by
      rw [EuclideanSpace.single, PiLp.single_add, add_right_comm]
    simp only [inverseWave, he, inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul,
      stepMultiplier, pow_succ]
    ring

/-- The Fourier estimate used for the actual two stencils of (2.11),
at arbitrary base point x in a single spatial slice. -/
theorem spatial_difference_fourier_bound (k : Kernel) {s η h : ℝ}
    (hη : 0 ≤ η) (hηm : η ≤ (differenceOrder k : ℝ)) (hgap : η < s - 3 / 2)
    (hh : 0 ≤ h) {g : Vel → ℝ} (hg : Continuous g) (hi : Integrable g)
    (hE : Integrable (fun ξ : Vel =>
      (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2)) (x : Vel) :
    |spatialDifference k (fun j => g (EuclideanSpace.single (0 : Fin 3) (j * h) + x))| ≤
      (2 + 2 * π) ^ differenceOrder k * h ^ η *
        (spatialEmbeddingConstant s η *
          Real.sqrt (∫ ξ : Vel, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (fun z => (g z : ℂ)) ξ‖ ^ 2)) := by
  let F := 𝓕 (fun x => (g x : ℂ))
  let n := differenceOrder k
  let y : Vel := EuclideanSpace.single (0 : Fin 3) h
  have hy : ‖y‖ = h := by
    simp only [y, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hh]
  have hFm : Measurable F := (slice_fourier_continuous hi.ofReal).measurable
  obtain ⟨hF, hUF, hbd⟩ := weighted_frequency_bound hη hgap hFm hE
  have hmul : 0 ≤ (2 + 2 * π) ^ n * h ^ η := by positivity
  let u := fun a : ℝ => g (EuclideanSpace.single (0 : Fin 3) a + x)
  change |spatialDifference k (fun j => u (j * h))| ≤ _
  rw [spatial_difference_eq_axisDelta k h u, ← Real.norm_eq_abs, ← Complex.norm_real]
  unfold u
  rw [axisDelta_fourier hg hi hF]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbd hmul)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hUF.const_mul _) (Eventually.of_forall fun ξ => ?_)
  rw [norm_inverseWave, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [hy] using stepMultiplier_pow_le y ξ hη hηm) (norm_nonneg _)

end BoltzmannSoft
