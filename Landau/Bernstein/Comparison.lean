module

public import Landau.Bernstein.Input

/-!
# Closing the low-order bootstrap

At the first running maximum of height a² the bound on the energy holds
at all preceding times, in particular at the delayed time. For k = 2,
a ≤ 1/2 gives both the lower bound and the uniform coefficient bounds.
The logarithmic comparison then keeps the solution in this range for
a single, positive amplitude threshold, independently of the horizon.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Landau.Bernstein

variable {n k : ℕ} {ε ε₀ T t a R B : ℝ} {g : ℝ → Phase → ℝ}

/-- A running bound on the energy gives the current norm including the incoming data. -/
theorem norm_of_curve (hg : Approximation ε n T g) (ht : t ∈ Icc (0 : ℝ) T)
    (hP : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → NormBound k s B initial)
    (ha : 0 ≤ a) (hq : ∀ q, curve k g t q ≤ a ^ 2) :
    NormBound k (1 - t) (B + a) (g t) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr (ht.2.trans hg.time.2.le)
  exact normBound_of_sub (hg.smooth.smooth _ ht) (hP _ hs (sub_le_self _ ht.1))
    (normBound_of_energy hs ha hq)

/-- Maximum test for the delayed equation. The hypothesis on preceding values
can use lower-order control when k > 2. -/
theorem exists_peak (hk : 1 ≤ k) (hR : 1 ≤ R) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ} {m : ℝ},
      Approximation ε n T g →
      (∀ t ∈ Ioc (0 : ℝ) T, ∀ a, 0 ≤ a → a ≤ m →
        (∀ r ∈ Icc (0 : ℝ) t, ∀ q, curve k g r q ≤ a ^ 2) → History k t R a g) →
      AtPeak T (L * ε) m (curve k g) := by
  obtain ⟨C, hC, h⟩ := exists_slice_approximation hk hR
  refine ⟨peakCost k C, peakCost_pos k (zero_le_one.trans hC), ?_⟩
  intro ε n T g m hg hh t ht q a ha hm he hq
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hs := h hg ht' ha.le (hh t ht a ha.le hm hq)
  have hmax (p : Phase) : curve k g t p ≤ curve k g t q :=
    (hq t ⟨ht.1.le, le_rfl⟩ p).trans_eq he.symm
  exact ⟨_, curve_hasDerivWithinAt k hg ht' q, hs.peak hg.pos.le q hmax he.le⟩

/-- The cap one half suffices for all inputs to the order-two estimate. -/
theorem history_two (hg : Approximation ε n T g) (ht : t ∈ Ioc (0 : ℝ) T)
    (hP : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → NormBound 2 s B initial)
    (ha : 0 ≤ a) (hm : a ≤ 1 / 2)
    (hq : ∀ r ∈ Icc (0 : ℝ) t, ∀ q, curve 2 g r q ≤ a ^ 2) :
    History 2 t (B + 1) a g := by
  intro r hr
  have hrT := Icc_subset_Icc_right ht.2 hr
  have hs : 0 ≤ 1 - r := sub_nonneg.mpr (hrT.2.trans hg.time.2.le)
  refine ⟨fun q => lower_of_energy hs ha hm (hq r hr q), ?_⟩
  intro l hl
  rw [growth_low hl, mul_one]
  exact normBound_mono hs hl (add_le_add le_rfl (by linarith only [hm]))
    (norm_of_curve hg hrT hP ha (hq r hr))

/-- All information from the low-order argument, with the same constants
for all approximations below a single threshold. -/
structure Base (ε₀ R : ℝ) : Prop where
  /-- The amplitude interval is nontrivial. -/
  threshold : ε₀ ∈ Ioc (0 : ℝ) 1
  /-- Numerical normalisation. -/
  one : 1 ≤ R
  /-- Lower pointwise bound for all subsequent uses of Cauchy–Schwarz. -/
  lower : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}, ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Phase, P q.1 q.2 / 2 ≤ g t q
  /-- Linear-in-amplitude closeness at the bootstrap order. -/
  close : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}, ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, NormBound 2 (1 - t) (R * ε) (g t - initial)
  /-- Bound on the full solution at the bootstrap order. -/
  norm : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}, ε ≤ ε₀ → Approximation ε n T g →
    ∀ t ∈ Icc (0 : ℝ) T, NormBound 2 (1 - t) R (g t)

/-- The order-two comparison closes uniformly, without any parameter
depending on norms above order two of the unknown. -/
theorem exists_base : ∃ ε₀ R : ℝ, Base ε₀ R := by
  obtain ⟨B, hB, hP⟩ := normBound_P 2
  have hB1 : 1 ≤ B + 1 := le_add_of_nonneg_left hB
  obtain ⟨L, hL, hp⟩ := exists_peak (by decide : 1 ≤ 2) hB1
  let ε₀ := min 1 (1 / (16 * L))
  let R := max (B + 1) (4 * L)
  have ht : ε₀ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  have hsmall {ε : ℝ} (he : ε ≤ ε₀) : 16 * L * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right _ _))
  have hcap {ε : ℝ} (he : ε ≤ ε₀) : 4 * L * ε ≤ 1 / 2 := by
    linarith only [hsmall he]
  have hcurve {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}
      (he : ε ≤ ε₀) (hg : Approximation ε n T g) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ q, curve 2 g t q ≤ (4 * L * ε) ^ 2 :=
    bootstrap_order_two hg.time.2 hL hg.pos (hsmall he)
      (compactEnergy_approximation 2 hg)
      (hp hg (fun _ ht _ => history_two hg ht hP))
  refine ⟨ε₀, R, ht, hB1.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro ε n T g he hg t htt q
    have hs := sub_nonneg.mpr (htt.2.trans hg.time.2.le)
    have he' := hg.pos
    exact lower_of_energy hs (by positivity) (hcap he) (hcurve he hg t htt q)
  · intro ε n T g he hg t htt
    have hs := sub_nonneg.mpr (htt.2.trans hg.time.2.le)
    have he' := hg.pos
    exact normBound_mono hs le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) he'.le)
      (normBound_of_energy hs (by positivity) (hcurve he hg t htt))
  · intro ε n T g he hg t htt
    have hs := sub_nonneg.mpr (htt.2.trans hg.time.2.le)
    have he' := hg.pos
    have hle : B + 4 * L * ε ≤ R :=
      (add_le_add le_rfl ((hcap he).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))).trans (le_max_left _ _)
    exact normBound_mono hs le_rfl hle (norm_of_curve hg htt hP (by positivity) (hcurve he hg t htt))

end Landau.Bernstein
