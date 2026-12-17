module

public import Landau.Data.Weights
public import Mathlib.Tactic.IntervalCases

/-!
# Numerical derivative bounds for the bootstrap

The low-order argument of §§3.2–3.3 only needs the initial profile
through order four and the first two physical velocity derivatives
of each of the three weights p₀, p₁, p₂. Substitution into the
degree estimate of `Landau.Data.WeightAlgebra` gives fixed numbers
for all of these, as well as an ordinary derivative bound for (1.2).
-/

@[expose] public section
noncomputable section

namespace Landau

/-- A single explicit bound for all mixed initial derivatives through order four. -/
theorem normBound_P_numeric {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    NormBound 4 s ((10 : ℝ) ^ 12) (fun q => P q.1 q.2) := by
  refine normBound_P_of_le (fun n hn => ?_) hs hs'
  interval_cases n <;> norm_num [WeightAlgebra.bound]

/-- Both commutations by the physical velocity derivative at the low
orders of (2.2), with a common numerical coefficient. -/
theorem weight_Y_bound_numeric {j : ℕ} (hj : j ≤ 2) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (q : Phase) (i k : Fin 3) :
    let p := fun z : Phase => weight j s z.1 z.2
    |fderiv ℝ p q (yDir s i)| ≤ (10 : ℝ) ^ 6 * lam s q.1 q.2 * p q ∧
    |fderiv ℝ (fderiv ℝ p) q (yDir s i) (yDir s k)| ≤ (10 : ℝ) ^ 6 * lam s q.1 q.2 ^ 2 * p q := by
  refine weight_Y_le ?_ ?_ hs hs' q i k <;> interval_cases j <;> norm_num [WeightAlgebra.bound]

/-- Ordinary phase derivatives of P up to second order, with an explicit
constant for the initial H² and Cᵦ² estimate. -/
theorem P_deriv_norm_bound_numeric {n : ℕ} (hn : n ≤ 2) (q : Phase) :
    ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) q‖ ≤
      (10 : ℝ) ^ 6 * P q.1 q.2 * D (bracket q.2) ^ n := by
  refine (P_deriv_norm_le n q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (P_pos _ _).le)
      (pow_nonneg (D_pos (bracket_pos _)).le _))
  interval_cases n <;> norm_num [WeightAlgebra.bound]

end Landau
