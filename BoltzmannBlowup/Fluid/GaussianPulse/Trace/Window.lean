module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Sum

/-!
# Shell containing a prescribed time scale

In `eq:pulse`, the ratios of consecutive remaining-time scales
are fixed. The last shell in a window witnesses each lower power
law. Counting the shells between windows also handles critical orders.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {a g τ : ℝ} {n : ℕ}

/-- The active dyadic window at a given flight scale. -/
structure Window (a τ : ℝ) (n : ℕ) : Prop where
  /-- At the next shell the flight exceeds the chosen scale. -/
  next : sc (n+1) (-a) < τ
  /-- The current shell is still reached within the time window. -/
  current : τ ≤ sc n (-a)

/-- At late times there is always an active shell beyond any fixed cutoff. -/
theorem covering (ha : 0 < a) (N : ℕ) (T : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ n ≥ N, Window a (T-t) n := by
  let W := fun n => sc n (-a)
  have hm : Antitone W := by
    intro m n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold W
    rw [sc_add]
    exact mul_le_of_le_one_right (sc_nonneg _ _) (sc_le_one _ (neg_nonpos.mpr ha.le))
  have hw : T - W N < T := sub_lt_self _ (sc_pos _ _)
  have hz : Tendsto W atTop (𝓝 0) := tendsto_sc_zero (neg_lt_zero.mpr ha)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with t ht hτ
  have h : ∃ n, W n < T-t := (hz.eventually_lt_const (sub_pos.mpr ht)).exists
  have hi := Nat.find_spec h
  have hN : N < Nat.find h := lt_of_not_ge fun hle =>
    hi.not_ge ((by linarith only [hτ] : T-t ≤ W N).trans (hm hle))
  cases he : Nat.find h with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,by rwa [← he],?_⟩
    exact le_of_not_gt (Nat.find_min h (by omega))

/-- The flight ratio increases with the shell index. -/
theorem ratio_mono (ha : 0 < a) (hτ : 0 < τ) : Monotone (ratio a τ) := by
  intro m n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold ratio
  rw [sc_add]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (sc_nonneg _ _) (one_le_sc k ha.le)) hτ.le

/-- Flight ratio at the active shell. -/
theorem Window.small (h : Window a τ n) : ratio a τ n ≤ 1 := by
  rw [ratio,← le_div_iff₀ (sc_pos _ _),one_div,sc_inv]
  exact h.current

/-- Flight ratio at the first discarded shell. -/
theorem Window.large (h : Window a τ n) : 1 < ratio a τ (n+1) := by
  rw [ratio,← div_lt_iff₀ (sc_pos _ _),one_div,sc_inv]
  exact h.next

/-- With a dyadic power below two the active ratio lies in [1/4,1]. -/
theorem Window.range (h : Window a τ n) (ha : a < 2) :
    1/4 ≤ ratio a τ n ∧ ratio a τ n ≤ 1 := by
  refine ⟨?_,h.small⟩
  have hx := h.large
  rw [ratio,sc_add,← mul_assoc] at hx
  have hs : sc 1 a ≤ 4 := (sc_le 1 ha.le).trans_eq (by rw [sc_two,pow_one])
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact hx.le.trans (mul_le_mul_of_nonneg_left hs
    (ratio_pos a ((sc_pos _ _).trans h.next) n).le)

/-- A positive power of the active dyadic radius controls the inverse
power of the remaining time from below. -/
theorem Window.lower (h : Window a τ n) (ha : 0 < a) (hg : 0 < g) :
    τ ^ (-(g/a)) ≤ sc n g * sc 1 g := by
  have hp := Real.rpow_le_rpow_of_nonpos (sc_pos _ _) h.next.le
    (neg_nonpos.mpr (div_pos hg ha).le)
  rwa [sc_rpow,show -a * -(g/a) = g by field_simp,sc_add] at hp

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
