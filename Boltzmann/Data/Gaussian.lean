module

public import Boltzmann.Data.Analytic

/-!
# Completing the square and controlling the free density

In §1, after `eq:data` (1.2), the Gaussian tilt changes the location of the
spatial maximum by a bounded shift. We determine the maximum exactly and give
two-sided Gaussian estimates. In particular, any polynomial in the transported
bracket is absorbed. This gives the order-zero estimate in `eq:uniform` (4.6) for
the free and truncated profiles.

The main declarations are `free_completed_square`, `free_spatial_max`,
`peak_bounds`, `free_le_W` and `truncated_le_W`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open scoped RealInnerProductSpace

/-- Shift in the argument of the Gaussian obtained by completing the square. -/
def shift (p : ℝ) (v : Vel) : Vel := (tilt p / (2 * bracket v)) • v

/-- The shift is bounded independently of velocity. -/
theorem norm_shift_le (p : ℝ) (v : Vel) : ‖shift p v‖ ≤ tilt p / 2 := by
  have hv := bracket_pos v
  have ht : 0 ≤ tilt p := Real.sqrt_nonneg _
  rw [shift, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_le_bracket v) ht).trans_eq (by ring)

/-- Exact peak height, depending only on the amplitude, tail exponent and velocity. -/
def peak (p ε : ℝ) (v : Vel) : ℝ :=
  ε * bracket v ^ (-p) * Real.exp (‖shift p v‖ ^ 2)

/-- Completion of the square in the free density at any time. -/
theorem free_completed_square (p ε t : ℝ) (x v : Vel) :
    free p ε t x v = peak p ε v * Real.exp (-(‖Y t x v + shift p v‖ ^ 2)) := by
  have hv := bracket_pos v
  rw [free, peak, mul_assoc (ε * _), ← Real.exp_add, norm_add_sq_real, shift,
    real_inner_smul_right, real_inner_comm v]
  congr 2
  field_simp
  ring

/-- Sharp spatial maximum, including its attaining position. -/
theorem free_spatial_max (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (v : Vel) :
    IsGreatest (Set.range (fun x => free p ε t x v)) (peak p ε v) := by
  refine ⟨⟨-shift p v - (1 - t) • v, ?_⟩, ?_⟩
  · simp [free_completed_square, Y]
  · rintro _ ⟨x, rfl⟩
    change free p ε t x v ≤ peak p ε v
    have hv := bracket_pos v
    rw [free_completed_square]
    exact mul_le_of_le_one_right (by unfold peak; positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- Explicit meaning of the comparison for the spatial supremum in §1. -/
theorem peak_bounds (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (v : Vel) :
    ε * bracket v ^ (-p) ≤ peak p ε v ∧
    peak p ε v ≤ ε * bracket v ^ (-p) * Real.exp (tilt p ^ 2 / 4) := by
  have hv := bracket_pos v
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_shift_le p v) 2
  exact ⟨le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (sq_nonneg _)),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs])) (by positivity)⟩

private theorem norm_sum_sq_le (x y : Vel) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

/-- Uniform upper Gaussian bound for the tilted free solution. -/
theorem free_upper (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (x v : Vel) :
    free p ε t x v ≤ ε * bracket v ^ (-p) *
      Real.exp (tilt p ^ 2 / 2 - ‖Y t x v‖ ^ 2 / 2) := by
  have hv := bracket_pos v
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_shift_le p v) 2
  have hy := norm_sum_sq_le (Y t x v + shift p v) (-shift p v)
  rw [add_neg_cancel_right, norm_neg] at hy
  rw [free_completed_square, peak, mul_assoc (ε * _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs, hy]))
    (by positivity)

/-- Uniform lower Gaussian bound for the tilted free solution. -/
theorem free_lower (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (x v : Vel) :
    ε * bracket v ^ (-p) * Real.exp (-(tilt p ^ 2 / 4) - 2 * ‖Y t x v‖ ^ 2) ≤
      free p ε t x v := by
  have hv := bracket_pos v
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_shift_le p v) 2
  rw [free_completed_square, peak, mul_assoc (ε * _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hs, norm_sum_sq_le (Y t x v) (shift p v)])) (by positivity)

/-- Every nonnegative power of the transported bracket is absorbed by a half Gaussian. -/
theorem gaussian_le_bracket_rpow_neg {b : ℝ} (hb : 0 ≤ b) (y : Vel) :
    Real.exp (-(‖y‖ ^ 2) / 2) ≤ Real.exp ((1 + b ^ 2) / 2) * bracket y ^ (-b) := by
  rw [Real.rpow_def_of_pos (bracket_pos y), ← Real.exp_add, Real.exp_le_exp]
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_self (bracket_pos y).le) hb
  nlinarith only [hl, sq_nonneg (b - bracket y), bracket_sq y]

/-- An explicit constant for the polynomial envelope of the free datum. -/
def freeBound (p : ℝ) : ℝ := Real.exp (tilt p ^ 2 / 2 + (1 + m p ^ 2) / 2)

/-- Order-zero polynomial bound, uniform on the entire time axis. -/
theorem free_le_W {p ε : ℝ} (hp : 5 < p) (hε : 0 ≤ ε) (t : ℝ) (x v : Vel) :
    free p ε t x v ≤ freeBound p * ε * W p t x v := by
  have hv := bracket_pos v
  have hm : 0 ≤ m p := by unfold m; linarith
  refine (free_upper p hε t x v).trans ?_
  rw [sub_eq_add_neg, ← neg_div, Real.exp_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (gaussian_le_bracket_rpow_neg hm (Y t x v))
    (by positivity)).trans_eq ?_
  rw [freeBound, Real.exp_add, W, H]
  ring

/-- The envelope bound is unchanged by the velocity cutoffs of the final corollary. -/
theorem truncated_le_W {p ε : ℝ} (hp : 5 < p) (hε : 0 < ε) (R t : ℝ) (x v : Vel) :
    truncated p ε R t x v ≤ freeBound p * ε * W p t x v := by
  refine le_trans (mul_le_of_le_one_left (free_pos p hε t x v).le ?_) (free_le_W hp hε.le t x v)
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))

end Boltzmann
