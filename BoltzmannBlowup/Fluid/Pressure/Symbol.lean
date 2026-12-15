module

public import BoltzmannBlowup.Fluid.Pressure.Forward
public import BoltzmannBlowup.Fluid.Regular.KernelDifference
public import Mathlib.Analysis.Fourier.Inversion

/-!
# The double Riesz multiplier for pressure

For each ordered pair of coordinates, the pressure in `eq:NS`
uses the bounded symbol −ξᵢξⱼ/|ξ|² with value zero at the origin.
This gives all the integrable frequency moments needed in `sec:regular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open scoped FourierTransform Real
open BoltzmannBlowup.Fluid.Regular

/-- Double Riesz multiplier with the zero-frequency convention. -/
def coeff (i j : Idx) (k : Vel) : ℂ := ((-(k i * k j) / ‖k‖ ^ 2 : ℝ) : ℂ)

/-- Fourier transform multiplied by the pressure symbol. -/
def weighted (i j : Idx) (f : Vel → ℝ) : Vel → ℂ := coeff i j * hat f

/-- Real part of the inverse transform, yielding the pressure contribution
from one component of the quadratic tensor. -/
def solve (i j : Idx) (f : Scalar) : Scalar :=
  fun t x => (𝓕⁻ (weighted i j (f t)) x).re

/-- The symbol is measurable, including the prescribed value at zero. -/
theorem coeff_measurable (i j : Idx) : Measurable (coeff i j) := by
  unfold coeff
  exact Complex.continuous_ofReal.measurable.comp
    ((show Continuous (fun k : Vel => -(k i * k j)) by fun_prop).measurable.div
      (show Continuous (fun k : Vel => ‖k‖ ^ 2) by fun_prop).measurable)

/-- The multiplier has norm at most one. -/
theorem coeff_norm (i j : Idx) (k : Vel) : ‖coeff i j k‖ ≤ 1 := by
  by_cases h : k = 0
  · simp [coeff, h]
  simp only [coeff, Complex.norm_real, norm_div, norm_neg, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖k‖)]
  rw [div_le_iff₀ (by positivity), one_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le k i) (PiLp.norm_apply_le k j)
    (abs_nonneg _) (norm_nonneg _)

/-- Symbolic cancellation of the Laplacian, also at frequency zero. -/
theorem coeff_laplacian (i j : Idx) (k : Vel) :
    (∑ a, freq a k * freq a k) * coeff i j k = -(freq i k * freq j k) := by
  by_cases h : k = 0
  · simp [h, freq, coeff]
  have hn : (‖k‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hc : (∑ a, (k a : ℂ) ^ 2) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Complex.ofReal_sum, Complex.ofReal_pow]
  have he (a : Idx) : freq a k * freq a k =
      (2 * (π : ℂ) * Complex.I)^2 * (k a : ℂ)^2 := by rw [freq, ← sq, mul_pow]
  simp_rw [he]
  rw [← Finset.mul_sum, hc, coeff, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_mul, freq, freq]
  have hn' : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

variable {S t : ℝ} {f : Scalar}

/-- Uniform spatial Fourier bounds against an integrable function, with
arbitrarily high powers of the frequency included. -/
theorem Source.tail (hf : Source S f) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ k,
      ‖k‖ ^ n * ‖hat (f t) k‖ ≤ B * Regular.tail k := by
  obtain ⟨B, hB, hb⟩ := hf.rapid (n + 4)
  refine ⟨B, hB, fun t ht k => ?_⟩
  rw [Regular.tail, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_trans _ (hb t ht k)
  rw [pow_add, mul_right_comm]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

/-- The unweighted transform is integrable on each slice. -/
theorem Source.integrable_hat (hf : Source S f) (ht : t ∈ Icc 0 S) :
    Integrable (hat (f t)) := by
  obtain ⟨B, _, h⟩ := hf.tail 0
  refine (integrable_tail.const_mul B).mono'
    (fourier_cont (hf.integrable ht)).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  simpa only [pow_zero, one_mul] using h t ht k

/-- Pointwise domination of the weighted transform by the unweighted one. -/
theorem weighted_le (i j : Idx) (g : Vel → ℝ) (k : Vel) :
    ‖weighted i j g k‖ ≤ ‖hat g k‖ := by
  rw [weighted, Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_norm i j k)

/-- Measurability after multiplication by the symbol. -/
theorem Source.weighted_measurable (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    Measurable (weighted i j (f t)) :=
  (coeff_measurable i j).mul (fourier_cont (hf.integrable ht)).measurable

/-- Integrability after multiplication by the symbol. -/
theorem Source.integrable_weighted (hf : Source S f) (ht : t ∈ Icc 0 S) (i j : Idx) :
    Integrable (weighted i j (f t)) :=
  (hf.integrable_hat ht).mono (hf.weighted_measurable ht i j).aestronglyMeasurable
    (ae_of_all _ (weighted_le _ _ _))

/-- Every frequency moment of the weighted transform is integrable. -/
theorem Source.weighted_moment (hf : Source S f) (ht : t ∈ Icc 0 S)
    (i j : Idx) (n : ℕ) :
    Integrable (fun k => ‖k‖ ^ n * ‖weighted i j (f t) k‖) := by
  obtain ⟨B, _, h⟩ := hf.tail n
  refine (integrable_tail.const_mul B).mono'
    ((continuous_norm.pow n).measurable.mul
      (hf.weighted_measurable ht i j).norm).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖ ^ n * ‖weighted i j (f t) k‖)]
  exact (mul_le_mul_of_nonneg_left (weighted_le _ _ _ _) (by positivity)).trans (h t ht k)

/-- Spatial differentiation of the source multiplies the weighted
transform by the first-order symbol. -/
theorem Source.weighted_dx (hf : Source S f) (ht : t ∈ Icc 0 S) (i j a : Idx) (k : Vel) :
    weighted i j (dx a f t) k = freq a k * weighted i j (f t) k := by
  simp only [weighted, Pi.mul_apply, hf.hat_dx ht, mul_left_comm]

end BoltzmannBlowup.Fluid.Pressure
