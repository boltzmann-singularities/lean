module

public import Boltzmann.Fast.Principal

/-!
# Lower-order terms and absorption

This completes the quantitative comparison for the collision contribution
in `eq:blow` (1.4) (§2). `Bounds.lower_orders` sums the absolutely integrable
terms of positive slow order. `Principal.comparison` keeps the amplitude
threshold independent of time and point. The same constants work for
the sequence of truncated data in §6.

See `Fast.Principal.before_absorption` and `Fast.Principal.comparison`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set Filter Topology

/-- Combined cost of all positive slow orders, independent of t, x and v.
The sum is empty if k = 0. -/
def lowerCost (p γ s : ℝ) (N : Bool) (R : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k p γ s), ((k p γ s).choose (i + 1) : ℝ) *
    |cost p γ s N R (remainder p γ s N (i + 1))|

/-- The lower-order cost is nonnegative. -/
theorem lowerCost_nonneg (p γ s : ℝ) (N : Bool) (R : ℝ) : 0 ≤ lowerCost p γ s N R :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

variable {p γ s u ε D R c : ℝ} {N : Bool} {x v : Vel} {μ : Measure ℝ} {f g : Gas}

/-- The terms with derivatives on J give a uniform error of order ε². -/
theorem Bounds.lower_orders (B : Bounds p γ s N μ D ε f x v) (hR : 4 ≤ R)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    |expansion γ μ f x v (k p γ s) (1 - u) - term γ μ f x v 0 (k p γ s) (1 - u)| ≤
      D ^ 2 * ε ^ 2 * lowerCost p γ s N R := by
  rw [expansion, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, add_sub_cancel_right, lowerCost, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := B.abs_term_le_remainder
    (show i + 1 + (k p γ s - (i + 1)) ≤ k p γ s by omega) (by omega) hu hR
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm (D ^ 2 * ε ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
    (Nat.cast_nonneg _)

/-- Cost of all terms that stay bounded in the focusing limit. -/
def boundedCost (p γ s : ℝ) (N : Bool) (R D : ℝ) : ℝ :=
  D ^ 2 * (localCost p γ s N R + lowerCost p γ s N R)

/-- Nonnegativity of the bounded cost. -/
theorem boundedCost_nonneg (p γ s : ℝ) (N : Bool) (D : ℝ) (hR : 0 ≤ R) :
    0 ≤ boundedCost p γ s N R D :=
  mul_nonneg (sq_nonneg D) (add_nonneg (localCost_nonneg p γ s N hR)
    (lowerCost_nonneg _ _ _ _ _))

/-- Isolated scalar absorption of the cubic and bounded errors. The lower
estimate applies when the amplitude is small and the rate is large. -/
theorem absorb_errors {A B E ε r Q : ℝ} (hA : 0 < A) (hB : 0 < B) (hE : 0 ≤ E)
    (hε : 0 < ε) (hε' : ε ≤ A / (4 * B)) (hr : 1 ≤ r) (hr' : 4 * E / A ≤ r)
    (hl : A * ε ^ 2 * r ≤ -Q + E * ε ^ 2 + B * ε ^ 3 * r)
    (hu : -Q ≤ B * ε ^ 2 * r + E * ε ^ 2) :
    A / 2 * ε ^ 2 * r ≤ -Q ∧ -Q ≤ (B + E) * ε ^ 2 * r := by
  have hr0 := zero_lt_one.trans_le hr
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < 4 * B)).mp hε')
      (show 0 ≤ ε ^ 2 * r by positivity)
    have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp hr') (sq_nonneg ε)
    linarith only [hl, h₁, h₂]
  · linarith only [hu, le_mul_of_one_le_right (mul_nonneg hE (sq_nonneg ε)) hr]

/-- All velocity contributions combined, with the cubic error and the
lower-order terms still explicit. -/
theorem Principal.before_absorption (P : Principal p γ s N μ D ε c R u f g x v)
    {L U : ℝ}
    (hL : L * rate (alpha p γ s) (nu N s) u ≤ ∫ z, lowerRing p γ s N R u z)
    (hU : cost p γ s N R (damped p γ s N u) ≤ U * rate (alpha p γ s) (nu N s) u) :
    principalCoeff p γ s N c * L * ε ^ 2 * rate (alpha p γ s) (nu N s) u ≤
      -expansion γ μ f x v (k p γ s) (1 - u) + boundedCost p γ s N R D * ε ^ 2 +
      D ^ 2 * U * ε ^ 3 * rate (alpha p γ s) (nu N s) u ∧
    -expansion γ μ f x v (k p γ s) (1 - u) ≤
      D ^ 2 * U * ε ^ 2 * rate (alpha p γ s) (nu N s) u +
      boundedCost p γ s N R D * ε ^ 2 := by
  have hε := P.bounds.amplitude
  have ha := principalCoeff_pos p γ s N P.coeff
  have he := abs_le.mp (P.bounds.lower_orders P.radius P.time)
  have hl := mul_le_mul_of_nonneg_left hL (show 0 ≤ principalCoeff p γ s N c * ε ^ 2 by positivity)
  have hu := mul_le_mul_of_nonneg_left hU (show 0 ≤ D ^ 2 * ε ^ 3 by positivity)
  have ht := abs_le.mp ((P.bounds.abs_term_le (show 0 + k p γ s ≤ k p γ s by simp)
    P.time P.radius).trans (mul_le_mul_of_nonneg_left hU (by positivity)))
  have hlocal := mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg ε))
    (localCost_nonneg p γ s N (by linarith [P.radius] : 0 ≤ R))
  unfold boundedCost
  constructor
  · linarith only [P.integral_lower, he.2, hl, hu]
  · linarith only [ht.1, he.1, hlocal]

/-- The derivative of the collision operator has the signed growth of §2.
The constants are uniform over all data satisfying the listed slice bounds.
Here the time neighbourhood can be chosen independently of the amplitude. -/
theorem Principal.comparison (hp : Parameters p γ s N)
    (hD : 0 < D) (hc : 0 < c) (hR : 4 ≤ R) :
    ∃ ε₀ l U : ℝ, 0 < ε₀ ∧ 0 < l ∧ 0 < U ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ∀ {μ : Measure ℝ} {ε : ℝ} {f g : Gas} {x v : Vel}, ε ≤ ε₀ →
        Principal p γ s N μ D ε c R u f g x v →
        l * ε ^ 2 * rate (alpha p γ s) (nu N s) u ≤
          -iteratedDeriv (k p γ s) (fun a => collision γ μ (f a x) (f a x) v) (1 - u) ∧
        -iteratedDeriv (k p γ s) (fun a => collision γ μ (f a x) (f a x) v) (1 - u) ≤
          U * ε ^ 2 * rate (alpha p γ s) (nu N s) u := by
  obtain ⟨L, U, hL, hU, h⟩ := integrated_comparison hp hR
  let A := principalCoeff p γ s N c * L
  let B := D ^ 2 * U
  let E := boundedCost p γ s N R D
  have hA : 0 < A := mul_pos (principalCoeff_pos _ _ _ _ hc) hL
  have hB : 0 < B := by unfold B; positivity
  have hE : 0 ≤ E := boundedCost_nonneg _ _ _ _ _ (by linarith)
  refine ⟨A / (4 * B), A / 2, B + E, by positivity, by positivity, by positivity, ?_⟩
  have hrate := rate_tendsto_atTop (alpha p γ s) (nu N s)
  filter_upwards [h, hrate.eventually (eventually_ge_atTop 1),
    hrate.eventually (eventually_ge_atTop (4 * E / A))] with u hu hr hr'
  intro μ ε f g x v hε P
  rw [P.bounds.iteratedDeriv_collision le_rfl (inside_before P.time)]
  have hpre := P.before_absorption hu.1 hu.2
  exact absorb_errors hA hB hE P.bounds.amplitude hε hr hr' hpre.1 hpre.2

end Boltzmann.Fast
