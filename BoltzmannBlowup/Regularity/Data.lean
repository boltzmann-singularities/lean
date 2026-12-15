module

public import BoltzmannBlowup.Regularity.Weights
public import BoltzmannBlowup.Data.Chain
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed phase differences of smooth data

In §2 (`sec:regular`), derivative bounds for the regular initial data
control their mixed differences. Applying the mean value theorem for
each increment gives the product of their lengths in `mixed_mvt`.
-/

@[expose] public section
noncomputable section

open Metric
open scoped ContDiff

namespace BoltzmannBlowup.Regular

/-- The product of the increment norms is nonnegative. -/
theorem prod_nonneg (l : List Phase) : 0 ≤ (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons h l ih => simpa only [List.map_cons, List.prod_cons] using mul_nonneg (norm_nonneg h) ih

/-- Finite differences preserve smoothness. -/
theorem diff_smooth {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (l : List Phase) :
    ContDiff ℝ ∞ (diff F l) := by
  induction l with
  | nil => exact hF
  | cons h l ih => exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

/-- Control a mixed difference by the highest derivative on the ball
containing every intermediate translation. -/
theorem mixed_mvt {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (l : List Phase)
    (hl : ∀ h ∈ l, ‖h‖ ≤ 1) (z : Phase) (j : ℕ) {M : ℝ}
    (hM : ∀ w ∈ closedBall z (l.length : ℝ),
      ‖iteratedFDeriv ℝ (j + l.length) F w‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (diff F l) z‖ ≤ M * (l.map norm).prod := by
  induction l generalizing z j with
  | nil => simpa only [diff, List.length_nil, Nat.add_zero, List.map_nil, List.prod_nil, mul_one] using
             hM z (mem_closedBall_self (by simp))
  | cons h l ih =>
    have hd := diff_smooth hF l
    have hd' : ContDiff ℝ j (fun p => diff F l (p + h)) :=
      (hd.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    have hb (w : Phase) (hw : w ∈ closedBall z 1) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j (diff F l)) w‖ ≤ M * (l.map norm).prod := by
      rw [norm_fderiv_iteratedFDeriv]
      apply ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      intro y hy
      rw [show j + 1 + l.length = j + (h :: l).length by rw [List.length_cons]; omega]
      apply hM
      simp only [mem_closedBall, List.length_cons, Nat.cast_add, Nat.cast_one] at hy hw ⊢
      exact (dist_triangle y w z).trans (add_le_add hy hw)
    have hm := (convex_closedBall z (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := j) (mod_cast ENat.natCast_lt_top j) hd x)
      hb (mem_closedBall_self zero_le_one)
      (show z + h ∈ closedBall z 1 by
        simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hl h (List.mem_cons_self ..))
    change ‖iteratedFDeriv ℝ j ((fun p => diff F l (p + h)) - diff F l) z‖ ≤ _
    rw [iteratedFDeriv_sub hd' (hd.of_le (by simp)), Pi.sub_apply, iteratedFDeriv_comp_add_right]
    simp only [List.map_cons, List.prod_cons, add_sub_cancel_left] at hm ⊢
    exact hm.trans_eq (by ring)

end BoltzmannBlowup.Regular
