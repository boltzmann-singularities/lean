module

public import Landau.Basic

/-!
# Absolute comparison with free transport

The profile estimate in Theorem 1, (1.3) (`eq:profile`), controls
both the ratio to the free solution and the pointwise density. The
absolute values permit signed velocity slices in these two estimates.
-/

@[expose] public section
noncomputable section

open Set

namespace Landau.ProfileBound

/-- Uniform control on the ratio to the free solution. -/
theorem ratio_le {ε C : ℝ} {f : Gas} (hf : ProfileBound ε C f) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    |f t x v / free ε t x v| ≤ 1 + |C| * ε := by
  have he := hf t ht x v
  have hR := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hr := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hε.le)
    (Real.rpow_nonneg (bracket_pos v).le (-(1 / 2 : ℝ)))).trans
      (mul_le_of_le_one_right (mul_nonneg (abs_nonneg C) hε.le) hR)
  have h := abs_sub_abs_le_abs_sub (f t x v / free ε t x v) 1
  rw [abs_one] at h
  linarith only [h, he, hr]

/-- A pointwise upper bound in absolute value, also useful for signed slices. -/
theorem abs_le_free {ε C : ℝ} {f : Gas} (hf : ProfileBound ε C f) (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    |f t x v| ≤ (1 + |C| * ε) * free ε t x v := by
  have h := hf.ratio_le hε ht x v
  rwa [abs_div, abs_of_pos (free_pos hε _ _ _), div_le_iff₀ (free_pos hε _ _ _)] at h

end Landau.ProfileBound
