module

public import Boltzmann.Conventions

/-!
# Polynomial estimates for Povzner's argument

In §5, for `eq:mom` (5.1), it suffices to prove uniform moment estimates at all
even integer orders 2n+4. The incoming squared brackets h ≥ k are first mixed to x
and y, then perturbed by opposite displacements z and −z. The deterministic mixing
gives a deficit. The linear part of the perturbation cancels on averaging and its
quadratic remainder is controlled by the smaller incoming squared bracket.

The two polynomial inequalities are `power_deficit` and `remainder_bounds`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner

/-- A constant for the second-order remainder of a power. -/
def remainderConst : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * remainderConst n + (n + 2 : ℝ)

/-- Positivity of the coefficients of the power remainder. -/
theorem remainderConst_pos (n : ℕ) : 0 < remainderConst n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [remainderConst]; positivity

/-- The constant in the angular sign estimate. -/
def gapConst (n : ℕ) : ℝ := 32 * remainderConst n + 2

/-- The gap constant is greater than one. -/
theorem one_le_gapConst (n : ℕ) : 1 ≤ gapConst n := by
  unfold gapConst
  linarith only [remainderConst_pos n]

/-- Loss of the sum of powers under a deterministic averaging of two
nonnegative arguments. The explicit gap is uniform in the smaller input. -/
theorem power_deficit (n : ℕ) {h k x y : ℝ}
    (hk : 0 ≤ k) (hkx : k ≤ x) (hky : k ≤ y) (hs : x + y = h + k) :
    x ^ (n + 2) + y ^ (n + 2) + (h - x) * (h - y) * h ^ n ≤
      h ^ (n + 2) + k ^ (n + 2) := by
  have hxh : x ≤ h := by linarith
  have hyh : y ≤ h := by linarith
  have hh := hk.trans (hkx.trans hxh)
  induction n with
  | zero =>
    have hy : y = h + k - x := by linarith
    rw [hy, pow_zero, mul_one]
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxh) (sub_nonneg.mpr hkx)]
  | succ n ih =>
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hkx (n + 2))
      (sub_nonneg.mpr hxh)
    have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk hky (n + 2))
      (sub_nonneg.mpr hyh)
    have hsum := congrArg (fun a => a * k ^ (n + 2)) hs
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ x, pow_succ y, pow_succ h (n + 2),
      pow_succ k, pow_succ h n]
    linarith only [mul_le_mul_of_nonneg_right ih hh, hx, hy, hsum]

/-- Second-order remainder of a single power. -/
def remainder (n : ℕ) (x z : ℝ) : ℝ :=
  (x + z) ^ (n + 2) - x ^ (n + 2) - (n + 2 : ℝ) * x ^ (n + 1) * z

/-- The recurrence retains nonnegativity even for a negative displacement. -/
theorem remainder_succ (n : ℕ) (x z : ℝ) :
    remainder (n + 1) x z =
      (x + z) * remainder n x z + (n + 2 : ℝ) * x ^ (n + 1) * z ^ 2 := by
  unfold remainder
  simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
  ring

/-- A one-sided quadratic Taylor estimate and convexity with explicit constants. -/
theorem remainder_bounds (n : ℕ) {h x z : ℝ} (hx : 0 ≤ x) (hxh : x ≤ h)
    (hxz : 0 ≤ x + z) (hxzh : x + z ≤ 2 * h) :
    0 ≤ remainder n x z ∧ remainder n x z ≤ remainderConst n * h ^ n * z ^ 2 := by
  have hh := hx.trans hxh
  induction n with
  | zero =>
    rw [show remainder 0 x z = z ^ 2 by unfold remainder; push_cast; ring]
    simp [remainderConst, sq_nonneg]
  | succ n ih =>
    rw [remainder_succ, remainderConst]
    refine ⟨add_nonneg (mul_nonneg hxz ih.1) (by positivity), ?_⟩
    have h₁ := mul_le_mul hxzh ih.2 ih.1 (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxh (n + 1)) (show 0 ≤ n + (2 : ℝ) by positivity)) (sq_nonneg z)
    exact (add_le_add h₁ h₂).trans_eq (by ring)

end Boltzmann.Povzner
