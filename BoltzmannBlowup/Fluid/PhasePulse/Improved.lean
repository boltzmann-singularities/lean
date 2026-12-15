module

public import BoltzmannBlowup.Fluid.Pulse.Tail

/-!
# All improved velocity orders in the positive density exponent case

The improvement after `eq:data` (3.6) in §3 allows 3 + η in the
pointwise estimate for 0 < η < 1/130. The shell constant then has
geometric exponent (1+κ)η−d. We sum at this exponent, which can be
arbitrarily close to zero. The main results are `eventually_value`
for any admissible exponent and `eventually_improved` for the entire
range in the paper.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace BoltzmannBlowup.Fluid.PhasePulse

open Pulse

variable {ε d j η δ : ℝ}

/-- The exact exponent of the amplitude in a weight of velocity order j. -/
def exponent (d j : ℝ) : ℝ := power d 0 + (1+κ)*j

/-- Direct comparison with the transported weight, before summation. -/
theorem cell_value (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) (hj : 0 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t x v,
      |cell ε T S d n t x v| ≤ C * sc n (exponent d j) * narrow ε T j t x v := by
  obtain ⟨C,hC,h⟩ := S.value_bound hε T hd
  have hq := mul_pos hC (narrowCost_pos hε j)
  refine ⟨_,hq,fun n hn t x v => ?_⟩
  by_cases ha : cell ε T S d n t x v = 0
  · rw [ha, abs_zero]
    exact mul_nonneg (mul_nonneg hq.le (sc_nonneg _ _)) (narrow_pos _ _ _ _ _ _).le
  exact (h n hn t x v).trans ((active_of_cell ha).narrow_rate hε hj hC.le le_rfl)

/-- If the geometric exponent in a narrow weight is negative, the pulse
and all partial sums are uniformly small in that weight for large N. -/
theorem eventually_value (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    (hj : 0 ≤ j) (hm : exponent d j < 0) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, (∀ t x v, |pulse ε T S d N t x v| ≤ δ * narrow ε T j t x v) ∧
      ∀ J t x v, |cut ε T S d N J t x v| ≤ δ * narrow ε T j t x v := by
  obtain ⟨C,hC,h⟩ := cell_value S hε T hd hj
  let r (n : ℕ) := sc n (exponent d j)
  have hs : Summable r := summable_sc hm
  have ht := (tendsto_sum_nat_add r).const_mul C
  rw [mul_zero] at ht
  filter_upwards [S.ready_from, ht.eventually (ge_mem_nhds hδ)] with N hN hδ'
  have hsum (J : ℕ) : C * ∑ k ∈ Finset.range J, r (N+k) ≤ δ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hδ'
    simpa only [Nat.add_comm N] using
      ((summable_nat_add_iff N).mpr hs).sum_le_tsum (Finset.range J)
        (fun k _ => sc_nonneg _ _)
  have hcut (J : ℕ) (t : ℝ) (x v : Vel) :
      |cut ε T S d N J t x v| ≤ δ * narrow ε T j t x v := by
    unfold cut
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => h _ (hN.add k) t x v).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (hsum J) (narrow_pos _ _ _ _ _ _).le
  refine ⟨fun t x v => ?_, hcut⟩
  obtain ⟨J,hJ⟩ := (eventually_cut_velocity hε T S d N ‖v‖).exists
  rw [← hJ t x v le_rfl]
  exact hcut J t x v

/-- The geometric exponent is negative throughout the printed interval.
The inequality only needs d/(1+κ) ≥ 1/130. -/
theorem improved_margin (hη : η < 1/130) : exponent (densityPower true) (3+η) < 0 := by
  simp only [exponent, power, densityPower, κ, ite_true]
  linarith

/-- The bounded density branch admits every velocity exponent 3 + η
with 0 < η < 1/130. The same threshold in N works for all truncations. -/
theorem eventually_improved (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ) :
    ∀ᶠ N in atTop,
      (∀ t x v, |pulse ε T S (densityPower true) N t x v| ≤ δ * narrow ε T (3+η) t x v) ∧
      ∀ J t x v, |cut ε T S (densityPower true) N J t x v| ≤ δ * narrow ε T (3+η) t x v :=
  eventually_value S hε T (densityPower_upper true) (by positivity) (improved_margin hη') hδ

end BoltzmannBlowup.Fluid.PhasePulse
