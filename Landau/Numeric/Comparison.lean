module

public import Landau.Numeric.Higher
public import Landau.Numeric.Peak

/-!
# Explicit constants for the order-two comparison

The low-order argument of §3.2 needs the incoming profile up to order
four, two derivatives of the weights, cutoff and diffusion matrix, and
the column estimate (2.6) (`eq:CS`). Only the first two weighted norms
of the delayed input enter. We collect numerical versions of these
estimates for a single index in `LowOrder` and establish a common
amplitude threshold for any tail of indices satisfying them.

This isolates the order-two part of (3.1) (`eq:norm`) from higher-order
constants used for compactness.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
namespace Landau.Numeric
open Bernstein

/-- Low-order inputs to the Bernstein argument, with numerical constants
at a given cutoff index. The eventual validity is proved in `explicit_base`. -/
structure LowOrder (n : ℕ) : Prop where
  /-- The two derivatives tested in the equation, plus the two in its principal part. -/
  profile : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → NormBound 4 s (10 ^ 12) initial
  /-- Controls of the weight in the drift and zeroth order terms. -/
  weights : ∀ {j : ℕ}, j ≤ 2 → ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
    ∀ (q : Phase) (i l : Fin 3),
    |yGrad s (pWeight j s) q i| ≤ 10 ^ 6 * lam s q.1 q.2 * pWeight j s q ∧
    |fderiv ℝ (fderiv ℝ (pWeight j s)) q (yDir s i) (yDir s l)| ≤
      10 ^ 6 * lam s q.1 q.2 ^ 2 * pWeight j s q
  /-- The cutoff and its square, including their zeroth derivatives. -/
  cut : ∀ {l : ℕ}, l ≤ 2 → ∀ (I : Word l) (s : ℝ), s ∈ Icc 0 1 → ∀ q,
    |mixed I s (cutoff n) q| ≤ 1 ∧ |mixed I s (fun p => cutoff n p ^ 2) q| ≤ 1
  /-- The coefficient estimate after paying the two extra Y derivatives. -/
  coeff : ∀ s : ℝ, s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
    ∀ N : ℝ, NormBound 2 s N h → ∀ {l : ℕ}, l ≤ 2 → ∀ (I : Word l) (q : Phase) (i j : Fin 3),
    |mixed I s (fun p => cutMatrix (cutoff n) s h p i j) q| * lam s q.1 q.2 ^ 2 ≤
      10 ^ 20 * N * lam s q.1 q.2 ^ wCount I * Rate s q.2
  /-- The derivative of a column estimated against the diffusion square. -/
  cs : ∀ {s N : ℝ} {h : Phase → ℝ},
    s ∈ Ioc (0 : ℝ) 1 → 0 ≤ N → ContDiff ℝ ∞ h → (∀ k : ℕ, ∃ A : ℝ, NormBound k s A h) →
    NormBound 1 s N h → (∀ p : Phase, P p.1 p.2 / 2 ≤ h p) →
    ∀ (q : Phase) (d : Direction) (j : Fin 3) (ξ : Vel),
      |∑ i, mixed ![d] s (fun p => cutMatrix (cutoff n) s h p i j) q * ξ i| * lam s q.1 q.2 ≤
      10 ^ 20 * (1 + N) * Real.sqrt (form (cutMatrix (cutoff n) s h q) ξ ξ) *
        Real.sqrt (Lambda s) * lam s q.1 q.2 ^ wCount ![d]

namespace LowOrder

variable {n : ℕ} {ε T t a s : ℝ} {g : ℝ → Phase → ℝ} (H : LowOrder n)
include H

/-- Restricting the input estimate to the two bootstrap orders. -/
theorem initial_two (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    NormBound 2 s (10 ^ 12) initial :=
  normBound_mono hs (by decide) le_rfl (H.profile hs hs')

/-- At order two, a slice constant of 10⁴⁰ pays for every term of (3.4).
The available coefficient estimates can all use the same past norm. -/
theorem slice (hg : Approximation ε n T g) (ht : t ∈ Icc (0 : ℝ) T)
    (ha : 0 ≤ a) (hh : History 2 t (10 ^ 12 + 1) a g) :
    Slice 2 (1 - t) (10 ^ 40) a (g t) (g (delay n t)) (cutoff n)
      (cutMatrix (cutoff n) (1 - t) (g (delay n t))) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (ht.2.trans_lt hg.time.2), sub_le_self _ ht.1⟩
  have hd := delay_mem n ht.1
  have ht' := Icc_subset_Icc_right ht.2 hd
  obtain ⟨hp, hprev⟩ := hh _ hd
  have hle := sub_le_sub_left hd.2 (1 : ℝ)
  have hH := hprev.earlier hs.1.le (hs.1.trans_le hle) hle
  have hU := (hh t ⟨ht.1, le_rfl⟩).2
  have hb := finite_norm hg ht' hs
  have hh' := hg.smooth.smooth _ ht'
  have hnonneg : 0 ≤ g (delay n t) :=
    fun q => (div_nonneg (P_pos _ _).le (by norm_num)).trans (hp q)
  have h₂ := hH 2 le_rfl
  rw [growth_low (by decide : 2 ≤ 2), mul_one] at h₂
  have h₁ := normBound_mono hs.1.le (by decide : 1 ≤ 2) le_rfl h₂
  have hC : (10 : ℝ) ^ 12 + 1 ≤ 10 ^ 40 := by norm_num
  refine ⟨hs, by norm_num, ha, hg.smooth.smooth _ ht, hh', cutoff_smooth n,
    cut_coefficient_smooth n hs hh' hb,
    cutMatrix_posSemidef hs.1 hh'.continuous.measurable (hH 0 (by decide)) hnonneg (cutoff n),
    normBound_mono hs.1.le le_rfl (by norm_num) (H.profile hs.1.le hs.2), ?_,
    hU.mono hs.1.le ha hC, hH.mono hs.1.le ha hC, ?_, ?_, ?_⟩
  · intro j hj q i l
    have hw := H.weights hj hs.1.le hs.2 q i l
    have hwp := (pWeight_pos j hs.1.le q).le
    have hl := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
    have hW : (10 : ℝ) ^ 6 ≤ 10 ^ 40 := by norm_num
    exact ⟨hw.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hW hl) hwp),
      hw.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hW (sq_nonneg _)) hwp)⟩
  · intro l hl I q
    exact (H.cut hl I _ ⟨hs.1.le, hs.2⟩ q).2.trans (by norm_num)
  · intro l hl I q i j
    rw [growth_low hl, mul_one]
    have hrate := (P_pos _ _).le.trans (initial_le_rate hs q)
    have hlam := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
    have he := H.coeff _ hs _ hh' _ h₂ hl I q i j
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num) (pow_nonneg hlam _)) hrate)
  · intro q b j ξ
    have he := H.cs hs h₁.nonneg hh' hb h₁ hp q b j ξ
    rw [wCount_single] at he
    have hlam := zero_le_one.trans (one_le_lam hs.1.le q.1 q.2)
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (pow_nonneg hlam _))

/-- The actual order-two maximum test at an arbitrary running maximum below the cap. -/
theorem atPeak (hg : Approximation ε n T g) :
    AtPeak T (peakCost 2 (10 ^ 40) * ε) (1 / 2) (curve 2 g) := by
  intro t ht q a ha hm he hq
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have h := H.slice hg ht' ha.le (history_two hg ht H.initial_two ha.le hm hq)
  have hmax (p : Phase) : curve 2 g t p ≤ curve 2 g t q :=
    (hq t ⟨ht.1.le, le_rfl⟩ p).trans_eq he.symm
  exact ⟨_, curve_hasDerivWithinAt 2 hg ht' q, h.peak hg.pos.le q hmax he.le⟩

/-- Every index satisfying the numerical hypotheses enjoys a uniform
linear-in-amplitude bound on the square root of its order-two energy. -/
theorem curve_le (he : ε ≤ ((10 : ℝ) ^ 300)⁻¹) (hg : Approximation ε n T g)
    (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    curve 2 g t q ≤ (4 * peakCost 2 (10 ^ 40) * ε) ^ 2 :=
  bootstrap_order_two hg.time.2 (peakCost_pos 2 (by positivity)) hg.pos (numeric_small he)
    (compactEnergy_approximation 2 hg) (H.atPeak hg) t ht q

end LowOrder

/-- The amplitude and closeness constants are independent of the cutoff
index where the numerical bounds begin to hold. -/
theorem baseFrom_of_lowOrder {m : ℕ} (h : ∀ n, m ≤ n → LowOrder n) :
    BaseFrom ((10 : ℝ) ^ 300)⁻¹ (10 ^ 300) m := by
  have hR : (1 : ℝ) ≤ 10 ^ 300 := one_le_pow₀ (by norm_num)
  have hcap {ε : ℝ} (he : ε ≤ ((10 : ℝ) ^ 300)⁻¹) :
      4 * peakCost 2 (10 ^ 40) * ε ≤ 1 / 2 := by
    have h₁ {L x : ℝ} (hl : 16 * L * x ≤ 1) : 4 * L * x ≤ 1 / 2 := by linarith only [hl]
    exact h₁ (numeric_small he)
  have hpeak := peakCost_pos 2 (by positivity : (0 : ℝ) ≤ 10 ^ 40)
  refine ⟨⟨by positivity, inv_le_one_of_one_le₀ hR⟩, hR, ?_, ?_, ?_⟩
  · intro ε n T g hn he hg t htt q
    have hs := sub_nonneg.mpr (htt.2.trans hg.time.2.le)
    have he' := hg.pos
    exact lower_of_energy hs (by positivity) (hcap he) ((h n hn).curve_le he hg htt q)
  · intro ε n T g hn he hg t htt
    have hs := sub_nonneg.mpr (htt.2.trans hg.time.2.le)
    have he' := hg.pos
    exact normBound_mono hs le_rfl (mul_le_mul_of_nonneg_right numeric_closeCost he'.le)
      (normBound_of_energy hs (by positivity) ((h n hn).curve_le he hg htt))
  · intro ε n T g hn he hg t htt
    have hs := sub_nonneg.mpr (htt.2.trans hg.time.2.le)
    have he' := hg.pos
    have hle : 10 ^ 12 + 4 * peakCost 2 (10 ^ 40) * ε ≤ 10 ^ 300 :=
      (add_le_add le_rfl (hcap he)).trans ((by norm_num : (10 : ℝ) ^ 12 + 1 / 2 ≤ 10 ^ 13).trans
        (pow_le_pow_right₀ (by norm_num) (by decide)))
    exact normBound_mono hs le_rfl hle
      (norm_of_curve hg htt (h n hn).initial_two (by positivity) ((h n hn).curve_le he hg htt))

end Landau.Numeric
