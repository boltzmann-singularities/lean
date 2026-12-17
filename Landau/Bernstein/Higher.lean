module

public import Landau.Bernstein.Comparison

/-!
# The higher-order induction and differentiated right-hand side

Section 3.3. The bound at order k fixes all lower norms in the estimate at
order k + 1. Only the top norm grows with the current height, and the
Leibniz estimates allow just one such factor. Consequently the amplitude
threshold supplied by the low-order estimate is unchanged throughout.
After all orders are available we return to (3.3) with two spare orders
to retain the improved rate in (3.2).
-/

@[expose] public section
noncomputable section
open Set
namespace Landau.Bernstein

variable {n k : ℕ} {ε ε₀ T t a R B M : ℝ} {g : ℝ → Phase → ℝ}

/-- A fixed-order norm estimate, uniform in the approximation parameters. -/
def UniformNorm (ε₀ : ℝ) (k : ℕ) (M : ℝ) : Prop :=
  ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}, ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, NormBound k (1 - t) M (g t)

namespace Base

variable (H : Base ε₀ R)
include H

/-- The bounds below and including the bootstrap order. -/
theorem norm_low (hk : k ≤ 2) : UniformNorm ε₀ k R := by
  intro ε n T g he hg t ht
  exact normBound_mono (sub_nonneg.mpr (ht.2.trans hg.time.2.le)) hk le_rfl
    (H.norm he hg t ht)

/-- Verify the inputs to the maximum test at order k + 1. At lower orders
we use the induction hypothesis, and at the highest order the running energy. -/
theorem history_higher (hk : 2 < k + 1) (hM : 1 ≤ M) (hprev : UniformNorm ε₀ k M)
    (hP : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → NormBound (k + 1) s B initial)
    (he : ε ≤ ε₀) (hg : Approximation ε n T g) (ht : t ∈ Ioc (0 : ℝ) T)
    (ha : 0 ≤ a) (hq : ∀ r ∈ Icc (0 : ℝ) t, ∀ q, curve (k + 1) g r q ≤ a ^ 2) :
    History (k + 1) t (max M B) a g := by
  intro r hr
  have hrT := Icc_subset_Icc_right ht.2 hr
  have hs := sub_nonneg.mpr (hrT.2.trans hg.time.2.le)
  refine ⟨H.lower he hg r hrT, ?_⟩
  intro j hj
  by_cases hjk : j ≤ k
  · have heq : growth (k + 1) a j = 1 := ite_eq_left (Or.inr (Nat.lt_succ_of_le hjk))
    rw [heq, mul_one]
    exact normBound_mono hs hjk (le_max_left _ _) (hprev he hg r hrT)
  · have heq : j = k + 1 := by omega
    subst j
    rw [growth, ite_eq_right (by omega), mul_add, mul_one]
    have hma : a ≤ max M B * a := le_mul_of_one_le_left ha (hM.trans (le_max_left _ _))
    exact normBound_mono hs le_rfl (add_le_add (le_max_right _ _) hma)
      (norm_of_curve hg hrT hP ha (hq r hr))

/-- The induction step uses a bound with arbitrary cap, so there is no new
smallness condition on ε. -/
theorem next_norm (hk : 2 < k + 1) (hM : 1 ≤ M) (hprev : UniformNorm ε₀ k M) :
    ∃ D : ℝ, 1 ≤ D ∧ UniformNorm ε₀ (k + 1) D := by
  obtain ⟨B, hB, hP⟩ := normBound_P (k + 1)
  obtain ⟨L, hL, hp⟩ := exists_peak (show 1 ≤ k + 1 by omega) (hM.trans (le_max_left M B))
  refine ⟨B + Real.exp (2 * L), (Real.one_le_exp_iff.mpr (by positivity)).trans
    (le_add_of_nonneg_left hB), ?_⟩
  intro ε n T g he hg t ht
  have htest (m : ℝ) : AtPeak T (L * ε) m (curve (k + 1) g) := by
    refine hp hg ?_
    intro r hr a ha _ hq
    exact H.history_higher hk hM hprev hP he hg hr ha hq
  have hpos := mul_pos hL hg.pos
  have hq := bound_higher_order hg.time.2 hpos (compactEnergy_approximation _ hg) htest t ht
  have hs := sub_nonneg.mpr (ht.2.trans hg.time.2.le)
  have ha := sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (show 0 ≤ 2 * (L * ε) by positivity))
  have hle : Real.exp (2 * (L * ε)) - 1 ≤ Real.exp (2 * L) :=
    (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hL.le (he.trans H.threshold.2)) (by norm_num)))
  exact normBound_mono hs le_rfl (add_le_add le_rfl hle) (norm_of_curve hg ht hP ha hq)

/-- The full collection of weighted norm estimates in (3.1). -/
theorem all_norm (k : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ UniformNorm ε₀ k M := by
  induction k with
  | zero => exact ⟨R, H.one, H.norm_low (by decide)⟩
  | succ k ih =>
    rcases le_or_gt (k + 1) 2 with hk | hk
    · exact ⟨R, H.one, H.norm_low hk⟩
    · obtain ⟨M, hM, hm⟩ := ih
      exact H.next_norm hk hM hm

/-- The quantitative bound in (3.2), including both branches of the rate. -/
theorem all_rhs (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
      ε ≤ ε₀ → Approximation ε n T g → ∀ (I : Word k) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ q : Phase, |mixed I (1 - t) (delayedRhs ε n g t) q| ≤
        D * ε * weight (wCount I) (1 - t) q.1 q.2 * Rate (1 - t) q.2 := by
  obtain ⟨M, hM, hm⟩ := H.all_norm (k + 2)
  obtain ⟨C, hC, h⟩ := exists_slice_approximation (show 1 ≤ k + 2 by omega) hM
  refine ⟨forcingCost (k + 2) C, forcingCost_nonneg _ (zero_le_one.trans hC), ?_⟩
  intro ε n T g he hg I t ht q
  have hh : History (k + 2) t M 0 g := by
    intro r hr
    have hrT := Icc_subset_Icc_right ht.2 hr
    have hs := sub_nonneg.mpr (hrT.2.trans hg.time.2.le)
    exact ⟨H.lower he hg r hrT, within_zero hs (hm he hg r hrT)⟩
  exact (h hg ht le_rfl hh).forcing_le rfl hg.pos.le le_rfl I q

end Base
end Landau.Bernstein
