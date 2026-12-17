module

public import Boltzmann.Angular.Law

/-!
# Comparing the angular scale with radial powers

In §2 (`eq:slow` (2.2), `eq:radial`) the angular scale `slowWeight` is positive
for every nonnegative radius and is comparable to a pure power times a
possible logarithm on the tail. `slowWeight_bounds` gives constants 1 and 8.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

/-- The regularised radial variable dominates both one and the radius. -/
theorem slow_sqrt_lower (r : ℝ) :
    1 ≤ Real.sqrt (1 + r ^ 2) ∧ r ≤ Real.sqrt (1 + r ^ 2) := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)
  have hn := Real.sqrt_nonneg (1 + r ^ 2)
  constructor <;> nlinarith [sq_nonneg r]

/-- Strict positivity of B for all nonnegative radii. -/
theorem slowWeight_pos (s : ℝ) (N : Bool) {r : ℝ} (hr : 0 ≤ r) : 0 < slowWeight s N r :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos (Real.log_pos (by linarith)) _)

/-- In condition (C) the slow weight is constant. -/
theorem slowWeight_cutoff (r : ℝ) : slowWeight 0 false r = 1 := by simp [slowWeight, nu]

/-- For the borderline non-cutoff law the slow weight is logarithmic. -/
theorem slowWeight_log (r : ℝ) : slowWeight 0 true r = Real.log (2 + r) := by
  simp [slowWeight, nu]

/-- For positive order there is no logarithmic factor. -/
theorem slowWeight_power {s : ℝ} (hs : 0 < s) (N : Bool) (r : ℝ) :
    slowWeight s N r = Real.sqrt (1 + r ^ 2) ^ (2 * s) := by
  simp [slowWeight, nu, hs.ne']

/-- The two large-radius comparisons in the passage from `eq:slow` to
`eq:radial`, including the logarithmic case. -/
theorem slowWeight_bounds {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (N : Bool)
    {r : ℝ} (hr : 2 ≤ r) :
    r ^ (2 * s) * Real.log r ^ nu N s ≤ slowWeight s N r ∧
    slowWeight s N r ≤ 8 * (r ^ (2 * s) * Real.log r ^ nu N s) := by
  have h0 : 0 < r := by linarith
  have hl := Real.log_pos (show 1 < r by linarith)
  have hlog : Real.log r ≤ Real.log (2 + r) :=
    Real.log_le_log h0 (by linarith)
  have hlog' : Real.log (2 + r) ≤ 2 * Real.log r := by
    have h : 2 + r ≤ r ^ 2 := by nlinarith
    have h' := Real.log_le_log (by positivity) h
    simpa [Real.log_pow] using h'
  have hpow : Real.sqrt (1 + r ^ 2) ^ (2 * s) ≤ 4 * r ^ (2 * s) := by
    have h : Real.sqrt (1 + r ^ 2) ≤ 2 * r := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h (by positivity : 0 ≤ 2 * s)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 2 * s ≤ (2 : ℝ))).trans ?_
    rw [Real.rpow_two]
    norm_num
  have hnl : Real.log (2 + r) ^ nu N s ≤ 2 * Real.log r ^ nu N s := by
    unfold nu
    split
    · simpa using hlog'
    · norm_num
  constructor
  · exact mul_le_mul (Real.rpow_le_rpow h0.le (slow_sqrt_lower r).2 (by positivity))
      (pow_le_pow_left₀ hl.le hlog _) (by positivity) (by positivity)
  · unfold slowWeight
    apply (mul_le_mul hpow hnl (pow_nonneg (hl.le.trans hlog) _) (by positivity)).trans
    exact le_of_eq (by ring)

end Boltzmann
