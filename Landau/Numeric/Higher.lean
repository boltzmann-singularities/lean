module

public import Landau.Bernstein.Bootstrap
public import Landau.Approximation.Steps
public import Landau.Limit.Equation

/-!
# The higher-order bounds with a prescribed low-order constant

The quantitative order-two argument of §§3.2–3.3 may start at any
fixed cutoff index. The higher-order induction keeps its threshold,
and compactness preserves the numerical low-order bounds.
-/

@[expose] public section
noncomputable section

open Filter Set
namespace Landau.Numeric

open Bernstein

/-- All information from the low-order argument, with the same constants
for all approximations with n ≥ m below a single threshold. -/
structure BaseFrom (ε₀ R : ℝ) (m : ℕ) : Prop where
  /-- The amplitude interval is nontrivial. -/
  threshold : ε₀ ∈ Ioc (0 : ℝ) 1
  /-- Numerical normalisation. -/
  one : 1 ≤ R
  /-- Lower pointwise bound for all subsequent uses of Cauchy–Schwarz. -/
  lower : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
    m ≤ n → ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Phase, P q.1 q.2 / 2 ≤ g t q
  /-- Linear-in-amplitude closeness at the bootstrap order. -/
  close : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
    m ≤ n → ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, NormBound 2 (1 - t) (R * ε) (g t - initial)
  /-- Bound on the full solution at the bootstrap order. -/
  norm : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
    m ≤ n → ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, NormBound 2 (1 - t) R (g t)

variable {m n k : ℕ} {ε ε₀ T t a R B M : ℝ} {g : ℝ → Phase → ℝ}

/-- A fixed-order norm estimate, uniform in the approximation parameters. -/
def UniformNormFrom (ε₀ : ℝ) (m k : ℕ) (M : ℝ) : Prop :=
  ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ},
    m ≤ n → ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, NormBound k (1 - t) M (g t)

namespace BaseFrom

variable (H : BaseFrom ε₀ R m)
include H

/-- The bounds below and including the bootstrap order. -/
theorem norm_low (hk : k ≤ 2) : UniformNormFrom ε₀ m k R := by
  intro ε n T g hm he hg t ht
  exact normBound_mono (sub_nonneg.mpr (ht.2.trans hg.time.2.le)) hk le_rfl
    (H.norm hm he hg t ht)

/-- Verify the inputs to the maximum test at order k + 1. At lower orders
we use the induction hypothesis, and at the highest order the running energy. -/
theorem history_higher (hk : 2 < k + 1) (hM : 1 ≤ M) (hprev : UniformNormFrom ε₀ m k M)
    (hP : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → NormBound (k + 1) s B initial)
    (hm : m ≤ n) (he : ε ≤ ε₀) (hg : Approximation ε n T g) (ht : t ∈ Ioc (0 : ℝ) T)
    (ha : 0 ≤ a) (hq : ∀ r ∈ Icc (0 : ℝ) t, ∀ q, curve (k + 1) g r q ≤ a ^ 2) :
    History (k + 1) t (max M B) a g := by
  intro r hr
  have hrT := Icc_subset_Icc_right ht.2 hr
  have hs := sub_nonneg.mpr (hrT.2.trans hg.time.2.le)
  refine ⟨H.lower hm he hg r hrT, ?_⟩
  intro j hj
  by_cases hjk : j ≤ k
  · have heq : growth (k + 1) a j = 1 := ite_eq_left (Or.inr (Nat.lt_succ_of_le hjk))
    rw [heq, mul_one]
    exact normBound_mono hs hjk (le_max_left _ _) (hprev hm he hg r hrT)
  · have heq : j = k + 1 := by omega
    subst j
    rw [growth, ite_eq_right (by omega), mul_add, mul_one]
    have hma : a ≤ max M B * a := le_mul_of_one_le_left ha (hM.trans (le_max_left _ _))
    exact normBound_mono hs le_rfl (add_le_add (le_max_right _ _) hma)
      (norm_of_curve hg hrT hP ha (hq r hr))

/-- The induction step uses a bound with arbitrary cap, so there is no new
smallness condition on ε. -/
theorem next_norm (hk : 2 < k + 1) (hM : 1 ≤ M) (hprev : UniformNormFrom ε₀ m k M) :
    ∃ D : ℝ, 1 ≤ D ∧ UniformNormFrom ε₀ m (k + 1) D := by
  obtain ⟨B, hB, hP⟩ := normBound_P (k + 1)
  obtain ⟨L, hL, hp⟩ := exists_peak (show 1 ≤ k + 1 by omega) (hM.trans (le_max_left M B))
  refine ⟨B + Real.exp (2 * L), (Real.one_le_exp_iff.mpr (by positivity)).trans
    (le_add_of_nonneg_left hB), ?_⟩
  intro ε n T g hm he hg t ht
  have htest (cap : ℝ) : AtPeak T (L * ε) cap (curve (k + 1) g) := by
    refine hp hg ?_
    intro r hr a ha _ hq
    exact H.history_higher hk hM hprev hP hm he hg hr ha hq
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
theorem all_norm (k : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ UniformNormFrom ε₀ m k M := by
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
      m ≤ n → ε ≤ ε₀ → Approximation ε n T g → ∀ (I : Word k) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ q : Phase, |mixed I (1 - t) (delayedRhs ε n g t) q| ≤
        D * ε * weight (wCount I) (1 - t) q.1 q.2 * Rate (1 - t) q.2 := by
  obtain ⟨M, hM, hm⟩ := H.all_norm (k + 2)
  obtain ⟨C, hC, h⟩ := exists_slice_approximation (show 1 ≤ k + 2 by omega) hM
  refine ⟨forcingCost (k + 2) C, forcingCost_nonneg _ (zero_le_one.trans hC), ?_⟩
  intro ε n T g hn he hg I t ht q
  have hh : History (k + 2) t M 0 g := by
    intro r hr
    have hrT := Icc_subset_Icc_right ht.2 hr
    have hs := sub_nonneg.mpr (hrT.2.trans hg.time.2.le)
    exact ⟨H.lower hn he hg r hrT, within_zero hs (hm hn he hg r hrT)⟩
  exact (h hg ht le_rfl hh).forcing_le rfl hg.pos.le le_rfl I q

/-- The estimates (3.1)–(3.2) on any smooth delayed approximation (3.3).
The sequence of constants and the amplitude threshold are chosen before
the approximation parameters and the function itself. -/
theorem uniform :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}, m ≤ n → ε ≤ ε₀ →
        Approximation ε n T g → UniformApproximation ε n T C g := by
  choose M _ hm using H.all_norm
  choose D _ hd using H.all_rhs
  let C (k : ℕ) := max R (max (M k) (D k))
  have hR (k : ℕ) : R ≤ C k := le_max_left _ _
  have hC (k : ℕ) : 1 ≤ C k := H.one.trans (hR k)
  have hM (k : ℕ) : M k ≤ C k := (le_max_left _ _).trans (le_max_right _ _)
  have hD (k : ℕ) : D k ≤ C k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro ε n T g hn he hg
  have hs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (ht.2.trans_lt hg.time.2), sub_le_self _ ht.1⟩
  refine ⟨hg, he.trans H.threshold.2, hC, H.lower hn he hg, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact normBound_mono (hs ht).1.le le_rfl (mul_le_mul_of_nonneg_right (hR 2) hg.pos.le)
      (H.close hn he hg t ht)
  · intro k t ht
    exact normBound_mono (hs ht).1.le le_rfl (hM k) (hm k hn he hg t ht)
  · intro k I a t ht q
    exact mixed_hasDerivWithinAt hg.smooth hg.rhs_smooth hg.equation I a ht q
  · intro k I t ht q
    have hr := (P_pos _ _).le.trans (initial_le_rate (hs ht) q)
    exact (hd k hn he hg I t ht q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD k) hg.pos.le) (weight_pos _ (hs ht).1.le _ _).le) hr)

/-- The order-two constant in the approximation also works for the limit
itself, independently of the constants in the differentiated equation. -/
theorem limit_bounds {C : ℕ → ℝ} (he : ε ≤ ε₀) (X : Limit.Convergent ε C) :
    (∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (R * ε) (X.solution t - initial)) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) R (X.solution t)) := by
  have hm := X.growth.eventually (eventually_ge_atTop m)
  constructor
  · intro t ht n hn I q
    change |mixed I _ (fun p => X.solution t p - initial p) q| ≤ _
    rw [mixed_sub I _ (X.smooth ht) initial_smooth]
    apply le_of_tendsto ((X.tendsto_mixed ht I (1 - t) q).sub_const _).abs
    filter_upwards [hm, X.covers ht.2] with r hr hr'
    have h := (X.valid r).toApproximation
    have ht' : t ∈ Icc 0 (horizon (X.index r)) := ⟨ht.1, hr'⟩
    rw [← mixed_sub I _ (h.smooth.smooth _ ht') initial_smooth]
    exact H.close hr he h t ht' hn I q
  · intro t ht n hn I q
    apply le_of_tendsto (X.tendsto_mixed ht I (1 - t) q).abs
    filter_upwards [hm, X.covers ht.2] with r hr hr'
    exact H.norm hr he (X.valid r).toApproximation t ⟨ht.1, hr'⟩ hn I q

/-- The nonlinear construction preserves the prescribed threshold and
order-two constant. Only the auxiliary all-order bounds use the sequence C. -/
theorem exists_controlled :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ g, Controlled ε C g ∧
      (∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) (R * ε) (g t - initial)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, NormBound 2 (1 - t) R (g t)) := by
  obtain ⟨C, hC, hu⟩ := H.uniform
  refine ⟨C, hC, fun ε he => ?_⟩
  let index (r : ℕ) := m + (r + 1)
  have hg : Tendsto index atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ index r by unfold index; omega) tendsto_id
  have hi (r : ℕ) : m < index r := Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have ha (r : ℕ) : ∃ f, Approximation ε (index r) (horizon (index r)) f :=
    exists_approximation he.1 ((Nat.zero_le _).trans_lt (hi r)) (horizon_mem _)
  choose f hf using ha
  let X : Limit.Family ε C := ⟨index, hg, f, fun r => hu (hi r).le he.2 (hf r)⟩
  obtain ⟨Y⟩ := X.extract
  exact ⟨Y.solution, Y.controlled, H.limit_bounds he.2 Y⟩

end BaseFrom
end Landau.Numeric
