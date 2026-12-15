module

public import BoltzmannBlowup.Mild.Map

/-!
# Convergence rate of the positive iteration

The contraction of (2.5), `eq:map`, controls the error to any fixed
point on the positive ball. This is used both for regularity of the
representative and in the passage to the limit for moments in §2.3.

Main declaration `IsMildFixedPoint.picard_gap`.
-/

@[expose] public section

namespace BoltzmannBlowup

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- Quantitative convergence to any fixed point on the positive ball. -/
theorem IsMildFixedPoint.picard_gap (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (n : ℕ) :
    GasGap k (2 * d * (1 / 2) ^ n) (picard (mildMap k d) n) f := by
  induction n with
  | zero =>
    intro t x v
    rw [picard, zero_sub, abs_neg, abs_of_nonneg (hf.1.nonneg t x v), pow_zero, mul_one]
    exact hf.1.le t x v
  | succ n ih =>
    have h := mildMap_contract k hd hs _ _ (mildMap_picard_ball k hd hs n) hf.1 _ (by positivity) ih
    rw [hf.2] at h
    rw [picard, show 2 * d * (1 / 2 : ℝ) ^ (n + 1) = 2 * d * (1 / 2) ^ n / 2 by ring]
    exact h

end BoltzmannBlowup
