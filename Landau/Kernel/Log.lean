module

public import Landau.Conventions
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Comparing logarithmic corrections

Concavity bounds for `L` from (1.2), used in the radial estimates of
`eq:Hj` and in the rescaling arguments of §4. These bounds keep all
logarithmic factors at the focusing scale.
-/

@[expose] public section
noncomputable section
open Set

namespace Landau

/-- Scaling the radius down loses at most the scale factor in the logarithm. -/
theorem L_mul_lower {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a * L r ≤ L (a * r) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show Real.exp 1 + r ∈ Ioi (0 : ℝ) from by exact mem_Ioi.mpr (by positivity))
    (mem_Ioi.mpr (Real.exp_pos 1)) ha (sub_nonneg.mpr ha') (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.log_exp,
    show a * (Real.exp 1 + r) + (1 - a) * Real.exp 1 = Real.exp 1 + a * r by ring] at h
  exact (le_add_of_nonneg_right (by simpa using sub_nonneg.mpr ha')).trans h

/-- Comparison of two radii in the low-velocity part of the potential. -/
theorem L_ratio_lower {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (hmr : m ≤ r) :
    m / r * L r ≤ L m := by
  have h := L_mul_lower hr.le (div_nonneg hm hr.le) ((div_le_one hr).mpr hmr)
  rwa [div_mul_cancel₀ _ hr.ne'] at h

/-- Scaling the radius up increases the logarithm by at most the scale factor. -/
theorem L_mul_upper {r a : ℝ} (hr : 0 ≤ r) (ha : 1 ≤ a) :
    L (a * r) ≤ a * L r := by
  have ha₀ := lt_of_lt_of_le zero_lt_one ha
  have h := L_mul_lower (mul_nonneg ha₀.le hr) (inv_nonneg.mpr ha₀.le)
    (inv_le_one_of_one_le₀ ha)
  rw [inv_mul_cancel_left₀ ha₀.ne', inv_mul_le_iff₀ ha₀] at h
  exact h

end Landau
