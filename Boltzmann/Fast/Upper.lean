module

public import Boltzmann.Fast.Tail

/-!
# Global upper bound for the fast-particle derivatives

In §2 between `eq:fast` (2.3) and `eq:radial` (2.4) one needs a common majorant, also
beyond the critical interval. We prove `iteratedDeriv_free_upper` and
`iteratedDeriv_truncated_upper` for every time and derivative order.
The logarithm of the bracket is bounded by the norm. Completing one square
then gives explicit constants for absorption by the tilted Gaussian.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open scoped RealInnerProductSpace

/-- The argument grows at most linearly with the displacement. -/
theorem abs_argument_le (p t : ℝ) (x z : Vel) :
    |argument p t x z| ≤ 2 * ‖Y t x z‖ + tilt p := by
  have hp := tilt_pos p
  have hz := bracket_pos z
  rw [argument_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_projection_le _ _) (by norm_num)
  · rw [abs_of_nonneg (by positivity : 0 ≤ tilt p * ‖z‖ / bracket z), div_le_iff₀ hz]
    exact mul_le_mul_of_nonneg_left (norm_le_bracket z) hp.le

/-- The polynomial factor costs at most j spatial weights. -/
theorem abs_hermite_argument_le (j : ℕ) (p t : ℝ) (x z : Vel) :
    |hermite j (argument p t x z)| ≤ (3 + tilt p + 2 * j) ^ j * H t x z ^ j := by
  rw [← mul_pow]
  apply abs_hermite_le
  have hH : 1 ≤ H t x z := one_le_bracket _
  have hy : ‖Y t x z‖ ≤ H t x z := norm_le_bracket _
  have hp := tilt_pos p
  have h := le_mul_of_one_le_right (show 0 ≤ 1 + tilt p + 2 * j by positivity) hH
  linarith only [abs_argument_le p t x z, hy, h]

/-- The shifted Gaussian absorbs an arbitrary nonnegative power of the bracket. -/
theorem exp_weighted_le (j : ℕ) (p : ℝ) (hm : 0 ≤ m p) (y z : Vel) :
    bracket y ^ j * Real.exp (-‖y‖ ^ 2 - tilt p * ⟪z, y⟫ / bracket z) ≤
      Real.exp (((j : ℝ) + m p + tilt p) ^ 2 / 4) * bracket y ^ (-m p) := by
  have h := (Real.log_le_sub_one_of_pos (bracket_pos y)).trans
    (show bracket y - 1 ≤ ‖y‖ by linarith [bracket_le y])
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (bracket_pos y),
    Real.rpow_def_of_pos (bracket_pos y), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (j : ℝ) + m p by positivity),
    (abs_le.mp (abs_tilt_term_le p z y)).1,
    sq_nonneg (2 * ‖y‖ - (j : ℝ) - m p - tilt p)]

/-- Uniform coefficient for the time derivative of order j. -/
def upperCoeff (p : ℝ) (j : ℕ) : ℝ :=
  (3 + tilt p + 2 * j) ^ j * Real.exp (((j : ℝ) + m p + tilt p) ^ 2 / 4)

/-- Positivity of the upper coefficient. -/
theorem upperCoeff_pos (p : ℝ) (j : ℕ) : 0 < upperCoeff p j := by
  have := tilt_pos p
  unfold upperCoeff
  positivity

/-- Global version of the time-derivative bound in `eq:approx` for the free term. -/
theorem iteratedDeriv_free_upper (j : ℕ) {p : ℝ} (hp : 0 ≤ p) (ε t : ℝ) (x z : Vel) :
    |iteratedDeriv j (fun a => free p ε a x z) t| ≤
      upperCoeff p j * |ε| * ‖z‖ ^ j * W p t x z := by
  have hz := bracket_pos z
  have hA := tilt_pos p
  have hm : 0 ≤ m p := by unfold m; linarith
  rw [iteratedDeriv_free, free, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _), abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hz.le _), abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ‖z‖ ^ j * ((3 + tilt p + 2 * j) ^ j * H t x z ^ j) *
        (|ε| * bracket z ^ (-p) *
        Real.exp (-‖Y t x z‖ ^ 2 - tilt p * ⟪z, Y t x z⟫ / bracket z)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_hermite_argument_le j p t x z) (by positivity))
        (by positivity)
    _ = ((3 + tilt p + 2 * j) ^ j * |ε| * ‖z‖ ^ j * bracket z ^ (-p)) *
        (bracket (Y t x z) ^ j *
        Real.exp (-‖Y t x z‖ ^ 2 - tilt p * ⟪z, Y t x z⟫ / bracket z)) := by
      unfold H
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_weighted_le j p hm (Y t x z) z)
      (by positivity)).trans_eq (by unfold upperCoeff W H; ring)

/-- Truncating the Gaussian does not enlarge its time derivatives. -/
theorem iteratedDeriv_truncated_le (j : ℕ) (p ε R t : ℝ) (x z : Vel) :
    |iteratedDeriv j (fun a => truncated p ε R a x z) t| ≤
      |iteratedDeriv j (fun a => free p ε a x z) t| := by
  rw [iteratedDeriv_truncated_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg _)))

/-- The upper coefficient is independent of the truncation. -/
theorem iteratedDeriv_truncated_upper (j : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (ε R t : ℝ) (x z : Vel) :
    |iteratedDeriv j (fun a => truncated p ε R a x z) t| ≤
      upperCoeff p j * |ε| * ‖z‖ ^ j * W p t x z :=
  (iteratedDeriv_truncated_le j p ε R t x z).trans (iteratedDeriv_free_upper j hp ε t x z)

end Boltzmann.Fast
