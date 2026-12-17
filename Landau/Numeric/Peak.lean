module

public import Landau.Bernstein.Comparison

/-!
# A numerical peak constant at order two

For the estimates (3.1) (`eq:norm`) and (3.4) (`eq:comm`), the energy
at order two has exactly 43 summands. Bounding the reaction constant
with π ≤ 4 gives a simple polynomial bound on the coefficient of εΛ.
At the slice constant 10⁴⁰ the peak coefficient is at most 10²⁵⁰.
-/

@[expose] public section
noncomputable section
namespace Landau.Numeric
open Bernstein

/-- One empty word, six single letters and 36 ordered pairs. -/
theorem card_index_two : Fintype.card (Index 2) = 43 := by
  simp [Index, Word, Direction, Fintype.card_sigma, Fin.sum_univ_succ]

/-- Bounding the two quadratic costs by cubics and the factor 8π by 32. -/
theorem residualCost_two_le {C : ℝ} (hC : 1 ≤ C) : residualCost 2 C ≤ 767 * C ^ 3 := by
  have hs := pow_le_pow_right₀ hC (by decide : 2 ≤ 3)
  have hp := mul_le_mul_of_nonneg_right Real.pi_le_four (pow_nonneg (zero_le_one.trans hC) 3)
  unfold residualCost reactionCost
  linarith only [hs, hp]

/-- The square from absorption of the dissipation costs at most six powers
of the common slice constant. -/
theorem peakCost_two_le {C : ℝ} (hC : 1 ≤ C) : peakCost 2 C ≤ 10 ^ 10 * C ^ 6 := by
  have hc := zero_le_one.trans hC
  have hr := residualCost_nonneg 2 hc
  have hs : 1 + 43 * residualCost 2 C ≤ 10 ^ 5 * C ^ 3 := by
    linarith only [residualCost_two_le hC, one_le_pow₀ hC (n := 3)]
  calc
    _ = (1 + 43 * residualCost 2 C) ^ 2 := by
      rw [peakCost, peakFactor, card_index_two]
      push_cast
      ring
    _ ≤ (10 ^ 5 * C ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hs _
    _ = _ := by ring

/-- Explicit cost of the order-two maximum test. -/
theorem numeric_peakCost : peakCost 2 (10 ^ 40) ≤ 10 ^ 250 := by
  refine (peakCost_two_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))).trans_eq ?_
  rw [← pow_mul, ← pow_add]

/-- A single reciprocal power of ten is small enough for the barrier. -/
theorem numeric_small {ε : ℝ} (hε : ε ≤ ((10 : ℝ) ^ 300)⁻¹) :
    16 * peakCost 2 (10 ^ 40) * ε ≤ 1 := by
  have hc := peakCost_pos 2 (by positivity : (0 : ℝ) ≤ 10 ^ 40)
  refine (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 16 * peakCost 2 (10 ^ 40))).trans ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  refine (mul_le_mul_of_nonneg_left numeric_peakCost (by norm_num : (0 : ℝ) ≤ 16)).trans ?_
  rw [show (300 : ℕ) = 50 + 250 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The same power of ten dominates the closeness constant from the barrier. -/
theorem numeric_closeCost : 4 * peakCost 2 (10 ^ 40) ≤ 10 ^ 300 := by
  refine (mul_le_mul_of_nonneg_left numeric_peakCost (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [show (300 : ℕ) = 50 + 250 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Landau.Numeric
