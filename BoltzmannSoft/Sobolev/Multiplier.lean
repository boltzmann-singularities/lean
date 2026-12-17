module

public import BoltzmannSoft.Sobolev.Weight
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The multiplier bound in Theorem 1, `eq:sob` (1.4)

A spatial difference multiplies each inverse Fourier wave by the chord
joining its translated phase to one. We interpolate the uniform and
Lipschitz bounds for that chord at the fractional exponent η.
In the 2π convention, `stepMultiplier_pow_le_homogeneous` gives the
estimate at the end of §2.6. The form `stepMultiplier_pow_le` with the
inhomogeneous weight is used in the spatial Fourier estimate.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Real
open scoped RealInnerProductSpace

namespace BoltzmannSoft

/-- Fourier multiplier of one forward difference by a vector y. -/
def stepMultiplier (y ξ : Vel) : ℂ := (fourierChar ⟪ξ, y⟫ : ℂ) - 1

/-- Both endpoints of the chord lie on the unit circle. -/
theorem stepMultiplier_le_two (y ξ : Vel) : ‖stepMultiplier y ξ‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  simp [Circle.norm_coe]
  norm_num

/-- Lipschitz estimate for the same multiplier, in the 2π convention. -/
theorem stepMultiplier_le_linear (y ξ : Vel) :
    ‖stepMultiplier y ξ‖ ≤ 2 * π * (‖ξ‖ * ‖y‖) := by
  unfold stepMultiplier
  rw [fourierChar_apply, mul_comm _ Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * ⟪ξ, y⟫)).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ y) (by positivity)

/-- The homogeneous multiplier estimate of §2.6 for any displacement.
For y = h e₁ this gives the factor (h|ξ|)^η, also at zero frequency. -/
theorem stepMultiplier_pow_le_homogeneous (y ξ : Vel) {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hn : η ≤ (n : ℝ)) :
    ‖stepMultiplier y ξ‖ ^ n ≤ (2 + 2 * π) ^ n * (‖y‖ * ‖ξ‖) ^ η := by
  let r := ‖y‖ * ‖ξ‖
  have hr : 0 ≤ r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ 2 + 2 * π := by positivity
  rcases le_total r 1 with h | h
  · have hl : ‖stepMultiplier y ξ‖ ≤ (2 + 2 * π) * r := by
      refine (stepMultiplier_le_linear y ξ).trans ?_
      rw [mul_comm ‖ξ‖]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hr
    refine (pow_le_pow_left₀ (norm_nonneg _) hl n).trans ?_
    rw [mul_pow, ← Real.rpow_natCast r n]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hr h hη hn)
      (pow_nonneg hc n)
  · exact (pow_le_pow_left₀ (norm_nonneg _) ((stepMultiplier_le_two y ξ).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * π))) n).trans
      (le_mul_of_one_le_right (pow_nonneg hc n) (Real.one_le_rpow h hη))

/-- Fractional gain in the mesh size of any order up to the chosen stencil. -/
theorem stepMultiplier_pow_le (y ξ : Vel) {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hn : η ≤ (n : ℝ)) :
    ‖stepMultiplier y ξ‖ ^ n ≤
      (2 + 2 * π) ^ n * ‖y‖ ^ η * (1 + ‖ξ‖ ^ 2) ^ (η / 2) := by
  refine (stepMultiplier_pow_le_homogeneous y ξ hη hn).trans ?_
  rw [Real.mul_rpow (norm_nonneg y) (norm_nonneg ξ), ← mul_assoc,
    Real.rpow_div_two_eq_sqrt _ (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)) hη) (by positivity)

end BoltzmannSoft
