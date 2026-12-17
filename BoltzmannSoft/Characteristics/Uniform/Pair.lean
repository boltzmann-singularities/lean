module

public import BoltzmannSoft.Characteristics.Uniform.Shift

/-!
# The larger of the two outgoing brackets

The pointwise contribution to `eq:shell` (2.2), §2.1. The faster
velocity provides decay relative to the incoming profile, including
its logarithmic factor. The same `profile_pair` bound applies to
the outgoing pair for the gain and the incoming pair for the loss.
The same estimate applies to Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft.Uniform

open Parameters

variable {n : ℕ}

private theorem log_factor {v y : Vel n} (h : bracket v ≤ 2 * bracket y) :
    Real.log (Real.exp 1 + bracket v) ^ (9/10 : ℝ) ≤
      2 * Real.log (Real.exp 1 + bracket y) ^ (9/10 : ℝ) := by
  have hm := Real.log_le_log (add_pos (Real.exp_pos 1) (bracket_pos v))
    (show Real.exp 1 + bracket v ≤ 2 * (Real.exp 1 + bracket y) by
      linarith only [h, Real.exp_pos 1])
  rw [Real.log_mul (by norm_num) (add_pos (Real.exp_pos 1) (bracket_pos y)).ne'] at hm
  have hl : Real.log (Real.exp 1 + bracket v) ≤ 2 * Real.log (Real.exp 1 + bracket y) := by
    linarith only [hm, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      one_le_profile_log y]
  refine (Real.rpow_le_rpow (profile_log_pos v).le hl (by norm_num : (0 : ℝ) ≤ 9/10)).trans ?_
  rw [Real.mul_rpow (by norm_num) (profile_log_pos y).le]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
    (Real.rpow_nonneg (profile_log_pos y).le _)

/-- The fast factor pays both the incoming profile and a power of the
relative radius. The cost 16 is independent of the exponent γ. -/
theorem larger_factor (k : Parameters n) {v y : Vel n} {M : ℝ}
    (hv : bracket v ≤ M) (hy : M ≤ 2 * bracket y) :
    profile k y ≤ 16 * (bracket v / M) ^ degree k * profile k v := by
  have hv₀ := bracket_pos v
  have hy₀ := bracket_pos y
  have hlv := profile_log_pos v
  have hly := profile_log_pos y
  have hM := hv₀.trans_le hv
  have hp := degree_le k
  have hp₂ : (2 : ℝ) ^ degree k ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp).trans (by norm_num)
  have hM' : M ^ degree k ≤ 8 * bracket y ^ degree k := by
    refine (Real.rpow_le_rpow hM.le hy (degree_pos k).le).trans ?_
    rw [Real.mul_rpow (by norm_num) hy₀.le]
    exact mul_le_mul_of_nonneg_right hp₂ (by positivity)
  have hl := log_factor (hv.trans hy)
  have hz := mul_le_mul hM' hl (Real.rpow_nonneg hlv.le _) (by positivity)
  rw [profile, profile, Real.div_rpow hv₀.le hM.le]
  field_simp
  linarith only [hz]

/-- The larger outgoing bracket controls both V and the relative radius. -/
theorem larger_bracket {v w y z : Vel n}
    (he : ‖y‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) (hy : bracket z ≤ bracket y) :
    max (bracket v) ‖v - w‖ ≤ 2 * bracket y := by
  have hb := pow_le_pow_left₀ (bracket_pos z).le hy 2
  rw [bracket_sq, bracket_sq] at hb
  have hp := bracket_pos y
  have hr := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
  apply max_le
  · apply le_of_sq_le_sq _ (by positivity)
    rw [bracket_sq, mul_pow, bracket_sq]
    linarith only [he, hb, sq_nonneg ‖w‖, sq_nonneg ‖y‖]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, bracket_sq]
    linarith only [he, hb, hr, sq_nonneg (‖v‖ - ‖w‖)]

/-- Control the product of the two profiles using the larger bracket
and leave a sum of single profiles for angular integration. -/
theorem profile_pair (k : Parameters n) (v w y z : Vel n)
    (he : ‖y‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) :
    profile k y * profile k z ≤
      16 * (bracket v / max (bracket v) ‖v - w‖) ^ degree k * profile k v *
        (profile k y + profile k z) := by
  have hv := bracket_pos v
  have hB := profile_pos k v
  rcases le_total (bracket z) (bracket y) with h | h
  · exact mul_le_mul (larger_factor k (le_max_left _ _) (larger_bracket he h))
      (le_add_of_nonneg_left (profile_pos k y).le) (profile_pos k z).le (by positivity)
  · rw [mul_comm (profile k y) (profile k z)]
    have he' : ‖z‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := (add_comm _ _).trans he
    exact mul_le_mul (larger_factor k (le_max_left _ _) (larger_bracket he' h))
      (le_add_of_nonneg_right (profile_pos k z).le) (profile_pos k y).le (by positivity)

end BoltzmannSoft.Uniform
