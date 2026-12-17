module

public import Landau.Singularity.IncomingVelocity

/-!
# Scalar differentiation of the incoming spatial profile

For fixed velocity the spatial profile is a function of z=|y|².
Taking derivatives in z avoids division by |y|. This gives the
three-dimensional Laplacian even at the origin. The part coming
from the exponential is bounded by a constant times the profile
itself after using z d²/(1+z d²) ≤ 1.
-/

@[expose] public section
noncomputable section

open Real

namespace Landau.Singularity.RadialData

/-- Scalar profile with amplitude a and width parameter d. -/
def profile (a d z : ℝ) : ℝ :=
  a * ((1 + d ^ 2 * z)⁻¹) ^ 5 * exp (1 - √(1 + z))

/-- Rational factor in the logarithmic derivative. -/
def w (d z : ℝ) : ℝ := d ^ 2 * (1 + d ^ 2 * z)⁻¹

/-- Reciprocal bracket in the derivative of the exponential. -/
def b (z : ℝ) : ℝ := (√(1 + z))⁻¹

/-- First derivative divided by the profile. -/
def first (d z : ℝ) : ℝ := -5 * w d z - b z / 2

/-- Second derivative divided by the profile. -/
def second (d z : ℝ) : ℝ :=
  30 * w d z ^ 2 + 5 * w d z * b z + b z ^ 2 / 4 + b z ^ 3 / 4

/-- Part of the spatial Laplacian from the rational factor. -/
def rational (d z : ℝ) : ℝ := -30 * w d z + 120 * z * w d z ^ 2

/-- Contribution of all derivatives falling on the exponential. -/
def remainder (d z : ℝ) : ℝ :=
  -3 * b z + 20 * z * w d z * b z + z * b z ^ 2 + z * b z ^ 3

variable {z : ℝ}

private theorem reciprocal_deriv (d : ℝ) (hz : 0 ≤ z) :
    HasDerivAt (fun x : ℝ => (1 + d ^ 2 * x)⁻¹)
      (-(d ^ 2) * ((1 + d ^ 2 * z)⁻¹) ^ 2) z := by
  have h := (((hasDerivAt_id' z).const_mul (d ^ 2)).const_add 1).fun_inv (by positivity)
  refine h.congr_deriv ?_
  rw [mul_one, div_eq_mul_inv, inv_pow]

private theorem w_deriv (d : ℝ) (hz : 0 ≤ z) :
    HasDerivAt (w d) (-(w d z ^ 2)) z := by
  refine ((reciprocal_deriv d hz).const_mul (d ^ 2)).congr_deriv ?_
  unfold w
  ring

private theorem root_deriv (hz : 0 ≤ z) :
    HasDerivAt (fun x : ℝ => √(1 + x)) (b z / 2) z := by
  refine (((hasDerivAt_id' z).const_add 1).sqrt (by positivity)).congr_deriv ?_
  unfold b
  rw [div_eq_mul_inv, mul_inv]
  ring

private theorem b_deriv (hz : 0 ≤ z) :
    HasDerivAt b (-(b z ^ 3) / 2) z := by
  refine ((root_deriv hz).fun_inv (by positivity)).congr_deriv ?_
  unfold b
  rw [div_eq_mul_inv, ← inv_pow]
  ring

/-- First scalar derivative by the product rule. -/
theorem profile_deriv (a d : ℝ) (hz : 0 ≤ z) :
    HasDerivAt (profile a d) (profile a d z * first d z) z := by
  refine ((((reciprocal_deriv d hz).fun_pow 5).const_mul a).fun_mul
    ((root_deriv hz).const_sub 1).exp).congr_deriv ?_
  unfold profile first w
  ring

/-- Derivative of the first scalar derivative. -/
theorem profile_second (a d : ℝ) (hz : 0 ≤ z) :
    HasDerivAt (fun x => profile a d x * first d x) (profile a d z * second d z) z := by
  have h₁ := ((w_deriv d hz).const_mul (-5)).sub ((b_deriv hz).div_const 2)
  refine ((profile_deriv a d hz).fun_mul h₁).congr_deriv ?_
  simp only [Pi.sub_apply, first, second]
  ring

/-- The radial formula Δf(|y|²) = 6f′ + 4|y|²f″, separated into its
leading and lower order parts. -/
theorem laplacian_split (d z : ℝ) :
    6 * first d z + 4 * z * second d z = rational d z + remainder d z := by
  unfold first second rational remainder
  ring

/-- The leading expression recovers exactly the smooth radial Ψ of §4.5. -/
theorem rational_eq_psy (a d r : ℝ) :
    profile a d (r ^ 2) * rational d (r ^ 2) =
      a * d ^ 2 * psy (r * d) * exp (1 - R r) := by
  have hp : 0 < 1 + d ^ 2 * r ^ 2 := by positivity
  unfold profile rational w psy tail R
  rw [show 1 + (r * d) ^ 2 = 1 + d ^ 2 * r ^ 2 by ring]
  norm_num only [show (5 : ℕ) + 1 = 6 by decide, show (6 : ℕ) + 1 = 7 by decide]
  field_simp
  ring

/-- Uniform control of the terms containing derivatives of the exponential. -/
theorem abs_remainder_le (d : ℝ) (hz : 0 ≤ z) : |remainder d z| ≤ 25 := by
  have hb : 0 ≤ b z := by unfold b; positivity
  have hb' : b z ≤ 1 := inv_le_one_of_one_le₀
    (one_le_sqrt.mpr (le_add_of_nonneg_right hz))
  have h₁ : z * w d z ≤ 1 := by
    rw [w, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    linarith
  have h₂ : z * b z ^ 2 ≤ 1 := by
    rw [b, inv_pow, sq_sqrt (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have h₃ := mul_le_of_le_one_left hb h₁
  have h₄ : z * b z ^ 3 ≤ 1 := by
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_of_le_one_left hb h₂).trans hb'
  have hw : 0 ≤ w d z := by unfold w; positivity
  have h₅ : 0 ≤ z * w d z * b z := by positivity
  have h₆ : 0 ≤ z * b z ^ 2 := by positivity
  have h₇ : 0 ≤ z * b z ^ 3 := by positivity
  unfold remainder
  rw [abs_le]
  constructor <;> linarith

end Landau.Singularity.RadialData
