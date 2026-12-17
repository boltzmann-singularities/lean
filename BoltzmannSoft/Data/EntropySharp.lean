module

public import BoltzmannSoft.Data.Entropy

/-!
# The Gaussian entropy estimate with its exact constant

At the end of §2.2, after (2.7) (`eq:sup`), Theorem 1 uses a
Gaussian bound for the negative part of the entropy density.
`entropy_gaussian_bound` gives the displayed estimate, including its
factor exp(−1). The integrability proof in `Data.Entropy` already works
with a larger Gaussian. The scalar result `entropy_remainder_iff`
characterises the smallest admissible remainder at each phase point.
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft

/-- The tangent inequality for the exponential controls negative
entropy at every density, including a vacuum point. -/
theorem entropy_negative_part_le {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) :
    max (-(r * Real.log r)) 0 ≤ A * r + Real.exp (-1 - A) := by
  refine max_le ?_ (by positivity)
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr, zero_mul, mul_zero, neg_zero, zero_add]
    exact (Real.exp_pos _).le
  have h := Real.add_one_le_exp (-1 - A - Real.log r)
  rw [Real.exp_sub, Real.exp_log hr, le_div_iff₀ hr] at h
  linarith only [h]

/-- The Gaussian remainder is sharp, with equality at the density
exp(−1 − A) for every nonnegative value of the weight A. -/
theorem entropy_remainder_iff {A C : ℝ} (hA : 0 ≤ A) :
    (∀ r : ℝ, 0 ≤ r → max (-(r * Real.log r)) 0 ≤ A * r + C) ↔
      Real.exp (-1 - A) ≤ C := by
  constructor
  · intro h
    have he := (le_max_left _ _).trans (h _ (Real.exp_pos (-1 - A)).le)
    rw [Real.log_exp] at he
    linarith only [he]
  · intro h r hr
    exact (entropy_negative_part_le hA hr).trans (add_le_add_right h _)

/-- The precise pointwise estimate at the end of §2.2. -/
theorem entropy_gaussian_bound (x v : Vel) {r : ℝ} (hr : 0 ≤ r) :
    max (-(r * Real.log r)) 0 ≤
      (‖x‖ ^ 2 + ‖v‖ ^ 2) * r + Real.exp (-1 - ‖x‖ ^ 2 - ‖v‖ ^ 2) := by
  rw [sub_sub]
  exact entropy_negative_part_le (by positivity) hr

end BoltzmannSoft
