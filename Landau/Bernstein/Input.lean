module

public import Landau.Bernstein.Residual
public import Landau.Coefficient.Bounds
public import Landau.Diffusion.CS

/-!
# The inputs to the Bernstein estimates on a delayed slab

This module applies the estimates of §2 to the actual truncated matrix.
The constants in `exists_slice` are uniform in the slab, the approximation
index and the candidate comparison height. Quantitative control is used
only up to the order being estimated. Finiteness at every order follows
from the smoothness and support assumptions in the construction.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
namespace Landau.Bernstein

variable {k n : ℕ} {a R C s t T ε : ℝ} {f : Phase → ℝ} {g : ℝ → Phase → ℝ}

/-- Bounds at and below the current induction order. -/
def Within (k : ℕ) (s R a : ℝ) (f : Phase → ℝ) : Prop :=
  ∀ n, n ≤ k → NormBound n s (R * growth k a n) f

/-- At height zero all lower-order bounds are implied by a single norm. -/
theorem within_zero (hs : 0 ≤ s) (hf : NormBound k s R f) : Within k s R 0 f := by
  intro n hn
  rw [growth_zero, mul_one]
  exact normBound_mono hs hn le_rfl hf

/-- Enlarge the numerical constant at every order. -/
theorem Within.mono (hf : Within k s R a f) (hs : 0 ≤ s) (ha : 0 ≤ a) (hC : R ≤ C) :
    Within k s C a f :=
  fun n hn => normBound_mono hs le_rfl
    (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (one_le_growth ha _ _))) (hf n hn)

/-- Convert all delayed bounds to the current remaining time. -/
theorem Within.earlier {s' : ℝ} (hf : Within k s' R a f)
    (hs : 0 ≤ s) (hs' : 0 < s') (hle : s ≤ s') : Within k s R a f :=
  fun n hn => normBound_of_earlier hs hs' hle (hf n hn).nonneg (hf n hn)

/-- Each individual approximation has finite norms at each order on each
time slice, including for directions evaluated at a different remaining time. -/
theorem finite_norm (hg : Approximation ε n T g) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Ioc (0 : ℝ) 1) (k : ℕ) : ∃ N, NormBound k s N (g t) := by
  refine normBound_of_compact_perturbation hs (hg.smooth.smooth _ ht)
    (isCompact_closedBall (0 : Phase) (2 * n)) ?_ k
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
  exact hg.outside t ht q hq.le

/-- A single constant works for all indices up to the indicated order. -/
theorem finite_upper (k : ℕ) (c : ℕ → ℝ) : ∃ C : ℝ, ∀ n, n ≤ k → c n ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_Iic k).image c).bddAbove
  exact ⟨C, fun n hn => hC ⟨n, hn, rfl⟩⟩

/-- Consequence of the kernel bounds, cutoff bounds and weight estimates
for all pairs of input slices, uniformly in the comparison height. -/
theorem exists_slice (hk : 1 ≤ k) (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ}, 0 < n → ∀ {s a : ℝ} {u h : Phase → ℝ},
      s ∈ Ioc (0 : ℝ) 1 → 0 ≤ a → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h →
      (∀ b : ℕ, ∃ N, NormBound b s N h) → (∀ q, P q.1 q.2 / 2 ≤ h q) →
      Within k s R a u → Within k s R a h →
      Slice k s C a u h (cutoff n) (cutMatrix (cutoff n) s h) := by
  obtain ⟨B, _, hB⟩ := normBound_P (k + 2)
  choose w _ hw using weight_Y_bound
  obtain ⟨W, hW⟩ := finite_upper k w
  choose d _ hd using cut_coefficient_rate
  obtain ⟨D, hD⟩ := finite_upper k d
  obtain ⟨E, _, hE⟩ := cut_coefficient_cs
  obtain ⟨F, _, hF⟩ := cutoff_mixed_bound k
  obtain ⟨C, hC⟩ := (show ({R, B, W, D * R, E * (1 + R), F} : Set ℝ).Finite by simp).bddAbove
  have hRC : R ≤ C := hC (by simp)
  have hBC : B ≤ C := hC (by simp)
  have hWC : W ≤ C := hC (by simp)
  have hDC : D * R ≤ C := hC (by simp)
  have hEC : E * (1 + R) ≤ C := hC (by simp)
  have hFC : F ≤ C := hC (by simp)
  refine ⟨C, hR.trans hRC, ?_⟩
  intro n hn s a u h hs ha hu hh hb hp hU hH
  have hR0 := zero_le_one.trans hR
  have hnonneg : 0 ≤ h :=
    fun q => (div_nonneg (P_pos _ _).le (by norm_num)).trans (hp q)
  have h1 : NormBound 1 s R h := by
    simpa only [growth_low (by decide : 1 ≤ 2), mul_one] using hH 1 hk
  refine ⟨hs, hR.trans hRC, ha, hu, hh, cutoff_smooth n, cut_coefficient_smooth n hs hh hb,
    cutMatrix_posSemidef hs.1 hh.continuous.measurable (hH 0 (Nat.zero_le k)) hnonneg (cutoff n),
    normBound_mono hs.1.le le_rfl hBC (hB s hs.1.le hs.2), ?_,
    hU.mono hs.1.le ha hRC, hH.mono hs.1.le ha hRC, ?_, ?_, ?_⟩
  · intro j hj q i l
    have hwp := (pWeight_pos j hs.1.le q).le
    have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
    have hjC := (hW j hj).trans hWC
    have hder := hw j s hs.1.le hs.2 q i l
    exact ⟨hder.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hjC hl) hwp),
      hder.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hjC (sq_nonneg _)) hwp)⟩
  · intro l hl I q
    exact (hF n hn hl I s ⟨hs.1.le, hs.2⟩ q).2.trans hFC
  · intro l hl I q i j
    have hlC := (mul_le_mul_of_nonneg_right (hD l hl) hR0).trans hDC
    have hrate := (P_pos _ _).le.trans (initial_le_rate hs q)
    have hlam := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
    have he := hd l n hn s hs h (hh) _ (hH l hl) le_rfl I q i j
    rw [← mul_assoc (d l) R] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlC (zero_le_one.trans (one_le_growth ha _ _)))
      (pow_nonneg hlam _)) hrate)
  · intro q b j ξ
    have he := hE hn hs hR0 hh hb h1 hp q b j ξ
    rw [wCount_single] at he
    have hlam := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (pow_nonneg hlam _))

/-- Lower bound and weighted estimates up to and including the time being tested. -/
def History (k : ℕ) (t R a : ℝ) (g : ℝ → Phase → ℝ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) t, (∀ q : Phase, P q.1 q.2 / 2 ≤ g r q) ∧ Within k (1 - r) R a (g r)

/-- Specialise the preceding matrix and weight estimates to an actual delayed
approximation. Only values at the current time and its delay are used. -/
theorem exists_slice_approximation (hk : 1 ≤ k) (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ} {n : ℕ} {T t a : ℝ} {g : ℝ → Phase → ℝ},
      Approximation ε n T g → t ∈ Icc (0 : ℝ) T → 0 ≤ a → History k t R a g →
      Slice k (1 - t) C a (g t) (g (delay n t)) (cutoff n)
        (cutMatrix (cutoff n) (1 - t) (g (delay n t))) := by
  obtain ⟨C, hC, h⟩ := exists_slice hk hR
  refine ⟨C, hC, ?_⟩
  intro ε n T t a g hg ht ha hh
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (ht.2.trans_lt hg.time.2), sub_le_self _ ht.1⟩
  have hd := delay_mem n ht.1
  have hdT := Icc_subset_Icc_right ht.2 hd
  obtain ⟨hp, hH⟩ := hh _ hd
  have hle := sub_le_sub_left hd.2 (1 : ℝ)
  exact h hg.index_pos hs ha (hg.smooth.smooth _ ht) (hg.smooth.smooth _ hdT)
    (finite_norm hg hdT hs) hp (hh t ⟨ht.1, le_rfl⟩).2
    (hH.earlier hs.1.le (hs.1.trans_le hle) hle)

end Landau.Bernstein
