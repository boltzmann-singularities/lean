module

public import Landau.Bernstein.Time
public import Landau.Data.Weights

/-!
# Bounds for one time slice of the commuted equation

The induction of §3.3 only permits one highest-order norm in a product.
`growth` records this distinction for `eq:prod` and the reaction term.
The same bounds apply when k = 2, with no growth allowed at that order.
`Slice` lists the inputs from §2 at a fixed time, separately from the
energy of the unknown perturbation.

`normBound_of_compact_perturbation` gives finiteness of all the weighted
norms needed for differentiating under the integral, without using any
uniform estimate on the approximation.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff
namespace Landau.Bernstein

/-- A lower order factor costs one. Above order two the top order
is allowed to grow linearly in the comparison height. -/
def growth (k : ℕ) (a : ℝ) (n : ℕ) : ℝ := if n ≤ 2 ∨ n < k then 1 else 1 + a

/-- No order pays a loss for a zero comparison height. -/
@[simp] theorem growth_zero (k n : ℕ) : growth k 0 n = 1 := by simp [growth]

/-- The two bootstrap orders always cost one. -/
theorem growth_low {n : ℕ} (hn : n ≤ 2) (k : ℕ) (a : ℝ) : growth k a n = 1 :=
  ite_eq_left (Or.inl hn)

/-- Each growth allowance is at least one. -/
theorem one_le_growth {a : ℝ} (ha : 0 ≤ a) (k n : ℕ) : 1 ≤ growth k a n := by
  unfold growth
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right ha

/-- A single factor is at most linear in the height. -/
theorem growth_le {a : ℝ} (ha : 0 ≤ a) (k n : ℕ) : growth k a n ≤ 1 + a := by
  unfold growth
  split
  · exact le_add_of_nonneg_right ha
  · exact le_rfl

/-- Among factors in the reaction term or in `eq:prod` (at least two
derivatives on the coefficient), at most one can cost a higher-order norm. -/
theorem growth_mul_le {a : ℝ} {k l r : ℕ} (ha : 0 ≤ a) (hlr : l + r ≤ k + 2) :
    growth k a l * growth k a r ≤ 1 + a := by
  by_cases h : l ≤ 2 ∨ l < k
  · rw [show growth k a l = 1 from ite_eq_left h, one_mul]
    exact growth_le ha _ _
  · have h' : r ≤ 2 ∨ r < k := by omega
    rw [show growth k a r = 1 from ite_eq_left h', mul_one]
    exact growth_le ha _ _

/-- The scalar loss Λ dominates the sharper rate. -/
theorem rate_le_lambda {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel) : Rate s v ≤ Lambda s := by
  have hl : 1 ≤ Lambda s := by
    simpa using one_le_lambda_time (t := 1 - s) ⟨sub_nonneg.mpr hs.2, sub_lt_self _ hs.1⟩
  exact (min_le_left _ _).trans
    ((Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))

/-- Each reaction term has an extra P, which pays the sharper rate in (3.2). -/
theorem initial_le_rate {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : Phase) :
    initial q ≤ Rate s q.2 := by
  have hr := one_le_bracket q.2
  have hl : 1 ≤ Lambda s := by
    simpa using one_le_lambda_time (t := 1 - s) ⟨sub_nonneg.mpr hs.2, sub_lt_self _ hs.1⟩
  refine (P_le_B _ _).trans (le_min ((B_le_one hr).trans
    (Real.one_le_rpow hl (by norm_num))) ?_)
  have hbr := bracket_pos q.2
  have hs' := hs.1
  calc
    _ ≤ 1 / bracket q.2 ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (one_le_L hbr.le) (by norm_num))
    _ = bracket q.2 ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hbr.le, Real.rpow_two, one_div]
    _ ≤ bracket q.2 ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

/-- Restricting an order and enlarging a numerical bound preserves `NormBound`. -/
theorem normBound_mono {n k : ℕ} {s N M : ℝ} {f : Phase → ℝ} (hs : 0 ≤ s)
    (hk : n ≤ k) (hN : N ≤ M) (hf : NormBound k s N f) : NormBound n s M f :=
  fun _ hl I q => (hf (hl.trans hk) I q).trans
    (mul_le_mul_of_nonneg_right hN (weight_pos _ hs _ _).le)

/-- Add the unperturbed bound to a perturbation bound. -/
theorem normBound_of_sub {k : ℕ} {s N M : ℝ} {g : Phase → ℝ}
    (hg : ContDiff ℝ ∞ g) (hP : NormBound k s N initial)
    (hd : NormBound k s M (g - initial)) : NormBound k s (N + M) g := by
  intro n hn I q
  have he : mixed I s (g - initial) q = mixed I s g q - mixed I s initial q :=
    mixed_sub I s hg initial_smooth q
  have hh := hd hn I q
  rw [he] at hh
  rw [add_mul]
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp (hP hn I q)).1, (abs_le.mp hh).1],
    by linarith only [(abs_le.mp (hP hn I q)).2, (abs_le.mp hh).2]⟩)

/-- A smooth compact perturbation has finite weighted norm at each fixed time.
The bound here may depend on the perturbation and its support. -/
theorem normBound_of_compact_perturbation {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set Phase} (hK : IsCompact K)
    (hout : ∀ q ∉ K, g q = initial q) (k : ℕ) : ∃ N, NormBound k s N g := by
  obtain ⟨B, _, hB⟩ := normBound_P k
  have hh : ContDiff ℝ ∞ (g - initial) := hg.sub initial_smooth
  obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn
    (energy_smooth k hs.1.le hh).continuous.continuousOn
  refine ⟨B + Real.sqrt M, normBound_of_sub hg (hB s hs.1.le hs.2)
    (normBound_of_energy hs.1.le (Real.sqrt_nonneg M) fun q => ?_)⟩
  by_cases hq : q ∈ K
  · exact ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hm q hq)).trans
      (by rcases le_total M 0 with h | h; exact h.trans (sq_nonneg _); rw [Real.sq_sqrt h])
  · have he : g - initial =ᶠ[𝓝 q] (0 : Phase → ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with p hp
      exact sub_eq_zero.mpr (hout p hp)
    rw [energy_zero_of_eventuallyEq_zero k s he]
    exact sq_nonneg _

/-- The derivative of a matrix is taken entry by entry. -/
def matrixWord {n : ℕ} (I : Word n) (s : ℝ) (A : Phase → Mat) (q : Phase) : Mat :=
  Matrix.of fun i j => mixed I s (fun p => A p i j) q

/-- Inputs to the commutator estimates on one time slice. The allowance at order
n is encoded by `growth k a n`. The matrix may be degenerate. -/
structure Slice (k : ℕ) (s C a : ℝ) (g h χ : Phase → ℝ) (A : Phase → Mat) : Prop where
  /-- Remaining time on the pre-focusing slab. -/
  time : s ∈ Ioc (0 : ℝ) 1
  /-- One numerical constant dominates the constants needed for this order. -/
  one : 1 ≤ C
  /-- Height of the candidate upper barrier. -/
  height : 0 ≤ a
  /-- The unknown at the current time. -/
  current : ContDiff ℝ ∞ g
  /-- Delayed input at the earlier time. -/
  delayed : ContDiff ℝ ∞ h
  /-- Spatial cutoff. -/
  cutoff : ContDiff ℝ ∞ χ
  /-- Smoothness of the entries at fixed time. -/
  matrix : ∀ i j, ContDiff ℝ ∞ (fun q => A q i j)
  /-- Positive semidefiniteness even where the cutoff vanishes. -/
  psd : ∀ q, (A q).PosSemidef
  /-- The incoming profile, including the two derivatives in the equation. -/
  profile : NormBound (k + 2) s C initial
  /-- The weight derivatives in (2.2). -/
  weights : ∀ j, j ≤ k → ∀ q : Phase, ∀ i l : Fin 3,
    |yGrad s (pWeight j s) q i| ≤ C * lam s q.1 q.2 * pWeight j s q ∧
    |fderiv ℝ (fderiv ℝ (pWeight j s)) q (yDir s i) (yDir s l)| ≤
      C * lam s q.1 q.2 ^ 2 * pWeight j s q
  /-- The current derivative bounds up to order k. -/
  norm : ∀ n, n ≤ k → NormBound n s (C * growth k a n) g
  /-- The delayed bounds with the current W factors. -/
  past : ∀ n, n ≤ k → NormBound n s (C * growth k a n) h
  /-- Derivatives of the squared cutoff. -/
  cut : ∀ ⦃n : ℕ⦄, n ≤ k → ∀ (I : Word n) q, |mixed I s (fun p => χ p ^ 2) q| ≤ C
  /-- The coefficient bound (2.5) combined with (2.3). -/
  coeff : ∀ ⦃n : ℕ⦄, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
    |matrixWord I s A q i j| * lam s q.1 q.2 ^ 2 ≤
      C * growth k a n * lam s q.1 q.2 ^ wCount I * Rate s q.2
  /-- Cauchy–Schwarz bound (2.6) with the first-order norm absorbed in C. -/
  cs : ∀ (q : Phase) (d : Direction) (j : Fin 3) (ξ : Vel),
    |∑ i, matrixWord ![d] s A q i j * ξ i| * lam s q.1 q.2 ≤
      C * Real.sqrt (form (A q) ξ ξ) * Real.sqrt (Lambda s) * lam s q.1 q.2 ^ cost d

namespace Slice

variable {k : ℕ} {s C a : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat} (H : Slice k s C a g h χ A)
include H

/-- The constant is strictly positive. -/
theorem pos : 0 < C := zero_lt_one.trans_le H.one

/-- The logarithmic loss is at least one. -/
theorem log_one : 1 ≤ Lambda s := by
  simpa using one_le_lambda_time (t := 1 - s)
    ⟨sub_nonneg.mpr H.time.2, sub_lt_self _ H.time.1⟩

/-- The logarithmic loss is strictly positive. -/
theorem log_pos : 0 < Lambda s := zero_lt_one.trans_le H.log_one

/-- The sharp rate is positive everywhere. -/
theorem rate_pos (q : Phase) : 0 < Rate s q.2 :=
  (P_pos _ _).trans_le (initial_le_rate H.time q)

/-- The spatial derivative multiplier λ is strictly positive. -/
theorem lam_pos (q : Phase) : 0 < lam s q.1 q.2 :=
  zero_lt_one.trans_le (one_le_lam H.time.1.le _ _)

/-- Every entry is bounded by the rate after multiplication by λ². -/
theorem entry_rate (q : Phase) (i j : Fin 3) :
    |A q i j| * lam s q.1 q.2 ^ 2 ≤ C * Rate s q.2 := by
  simpa only [matrixWord, Matrix.of_apply, mixed_zero, growth_low (by decide : 0 ≤ 2),
    mul_one, wCount_empty, pow_zero] using H.coeff (Nat.zero_le k) ![] q i j

/-- Simplified entry bound with the logarithmic loss. -/
theorem entry (q : Phase) (i j : Fin 3) :
    |A q i j| * lam s q.1 q.2 ^ 2 ≤ C * Lambda s :=
  (H.entry_rate q i j).trans (mul_le_mul_of_nonneg_left (rate_le_lambda H.time _) H.pos.le)

end Slice
end Landau.Bernstein
