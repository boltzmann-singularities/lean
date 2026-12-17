module

public import Landau.Numeric.Main
public import Landau.Numeric.Entropy
public import Landau.Data.EntropyIdentity

/-!
# Explicit entropy production constant through the focusing time

Section 4.1 of Theorem 1 (`theo:main`). The constant logarithm of the
amplitude cancels by mass conservation. The order-two bound on g then
suffices for the numerical estimate on the entropy production rate.
The differential and integrated identities retain the same exact
velocity-pair dissipation as in the qualitative statement.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Landau.Numeric

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- The normalised entropy test costs at most 28 times the sum of the
moving brackets, with no amplitude dependence. -/
theorem entropy_test_le (hn : Estimates ε g) (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) :
    |1 + Real.log (g t q)| ≤ 28 * (bracket q.1 + bracket q.2) := by
  have hl : |Real.log (g t q)| ≤ 27 * (bracket q.1 + bracket q.2) := by
    have h := hn.range t ht q
    simpa only [Real.log_one, abs_zero, add_zero] using
      abs_log_le (y := q.1) (v := q.2) (r := g t q) zero_lt_one
        (by simpa only [one_mul] using h.1) (by simpa only [mul_one] using h.2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  linarith only [hl, one_le_bracket q.1, bracket_pos q.2]

/-- Explicit pointwise estimate on the normalised differentiated density. -/
theorem entropyDeriv_le (hg : Controlled ε C g) (hn : Estimates ε g)
    (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) :
    |entropyDeriv ε 1 g t q| ≤
      28 * 10 ^ 38 * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ) * entropyWeight q := by
  have hs : 1 - t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hp := P_pos q.1 q.2
  have he := hg.pos
  have hr : |movingRhs ε (1 - t) (g t) q| ≤
      10 ^ 38 * ε * P q.1 q.2 * Lambda (1 - t) ^ (1 / 4 : ℝ) := by
    have h := rhs_zero he.le hs (hg.smooth _ ht) (hn.norm _ ht) q
    rw [show (10:ℝ) ^ 12 * (10 ^ 13) ^ 2 = 10 ^ 38 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  rw [entropyDeriv, one_mul, abs_mul, abs_mul, abs_of_pos he]
  have hl := entropy_test_le hn ht q
  exact (mul_le_mul hl (mul_le_mul_of_nonneg_left hr he.le)
    (mul_nonneg he.le (abs_nonneg _)) ((abs_nonneg _).trans hl)).trans_eq
      (by unfold entropyWeight; ring)

/-- An explicit constant in the sharp quarter-power entropy production rate. -/
theorem dissipation_bound (hg : Controlled ε C g) (hn : Estimates ε g)
    (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ dissipationAt (physical ε g) t ∧
      dissipationAt (physical ε g) t ≤ 10 ^ 43 * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ) := by
  have hd := (hg.dissipation_bound ht).1
  have hs : 1 - t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hL := Real.rpow_nonneg (zero_le_one.trans (Kernel.one_le_Lambda hs)) (1 / 4 : ℝ)
  let A := 28 * 10 ^ 38 * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ)
  have hA : 0 ≤ A := mul_nonneg (by positivity) hL
  have h : |∫ q, entropyDeriv ε ε g t q ∂volume.prod volume| ≤ A * 1536 := by
    rw [hg.integral_entropyDeriv_normalise ht, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_entropyWeight.const_mul A)
      (.of_forall fun q => entropyDeriv_le hg hn ht q)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left integral_entropyWeight_le hA
  rw [hg.integral_entropyDeriv_eq ht, abs_neg, abs_of_nonneg hd] at h
  refine ⟨hd, h.trans ?_⟩
  rw [show A * 1536 = (28 * 10 ^ 38 * 1536) * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ)
    by unfold A; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hL

/-- Numerical version of the full integrated entropy identity, for the
same solution family as in the explicit focusing theorem. -/
theorem entropy_identity (hg : Controlled ε C g) (hn : Estimates ε g) :
    EntropyIdentity ε (10 ^ 43) (physical ε g) (focusTrace ε g) := by
  have h := hg.entropyIdentity
  exact ⟨h.flux, h.finite, h.limit, h.pairs, fun _ ht => dissipation_bound hg hn ht,
    h.derivative, h.integrable,
    integral_le_of_entropy_rate (by positivity) h.integrable
      (fun _ ht => (dissipation_bound hg hn ht).2), h.balance, h.endpoint⟩

end Landau.Numeric
