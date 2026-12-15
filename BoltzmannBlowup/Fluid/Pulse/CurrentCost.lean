module

public import BoltzmannBlowup.Fluid.Pulse.CurrentRate

/-!
# Uniform control of the current cost

The three terms from the approximation and two corrections in
`eq:free` have uniformly bounded finite sums at each fixed time
and vanishing finite sums as the focusing time approaches.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {T t A B : ℝ} {e : ℕ → ℝ}

/-- The three costs of a shell after parabolic rescaling. -/
def currentCost (T : ℝ) (e : ℕ → ℝ) (A B : ℝ) (t : ℝ) (n : ℕ) :=
  timeCost (clock T t n) * e n + Real.sqrt (ell T t) * (A * rate n) +
    B * timeGate (clock T t n) * rate n

/-- The correction from the positive part has a summable majorant. -/
theorem timeGate_small (T : ℝ) (N : ℕ) (hB : 0 ≤ B) :
    SmallSums T N (fun t n => B * timeGate (clock T t n) * rate n) := by
  refine smallSums_of_summable ?_ (rate_sum.mul_left B)
    (fun n => mul_nonneg hB (rate_pos n).le) ?_
  · intro n _
    simpa only [mul_zero,zero_mul] using ((timeGate_zero T n).const_mul B).mul_const (rate n)
  exact Eventually.of_forall fun t n _ =>
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB (min_le_right _ _)) (rate_pos n).le

/-- The signed error has the square root of the physical focusing scale as a prefactor. -/
theorem sqrt_small (T : ℝ) (N : ℕ) (A : ℝ) :
    SmallSums T N (fun t n => Real.sqrt (ell T t) * (A * rate n)) := by
  have ht := (ell_zero T).sqrt
  rw [Real.sqrt_zero] at ht
  refine smallSums_of_summable ?_ (rate_sum.mul_left |A|)
    (fun n => mul_nonneg (abs_nonneg _) (rate_pos n).le) ?_
  · intro n _
    simpa only [zero_mul] using ht.mul_const (A * rate n)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with t h n _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self A) (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) h.le)) (rate_pos n).le

/-- Vanishing cost for the complete series in the order of limits used in `eq:free`. -/
theorem currentCost_small (T : ℝ) (N : ℕ) (he : Tendsto e atTop (𝓝 0))
    (A : ℝ) (hB : 0 ≤ B) : SmallSums T N (currentCost T e A B) :=
  ((timeCost_small T N he).add (sqrt_small T N A)).add (timeGate_small T N hB)

/-- Every finite approximation has a common bound at a fixed time strictly before T. -/
theorem currentCost_bounded (ht : t < T) (N : ℕ) (he : Tendsto e atTop (𝓝 0))
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ J, ∑ k ∈ Finset.range J, currentCost T e A B t (N+k) ≤ C := by
  obtain ⟨D,hD⟩ := he.bddAbove_range
  obtain ⟨E,_,hE⟩ := timeCost_sum
  refine ⟨E * |D| + Real.sqrt (ell T t) * (A * tail N) + B * tail N,fun J => ?_⟩
  unfold currentCost
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hc (k : ℕ) : 0 ≤ timeCost (clock T t (N+k)) := by
    have h := clock_pos ht (N+k)
    unfold timeCost
    positivity
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      ((hD (mem_range_self (N+k))).trans (le_abs_self D)) (hc k)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hE _ _ ht N J) (abs_nonneg _)
  · rw [← Finset.mul_sum,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rate_le_tail N J) hA)
      (Real.sqrt_nonneg _)
  · refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hB (min_le_right _ _)) (rate_pos (N+k)).le).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rate_le_tail N J) hB

end BoltzmannBlowup.Fluid.Pulse
