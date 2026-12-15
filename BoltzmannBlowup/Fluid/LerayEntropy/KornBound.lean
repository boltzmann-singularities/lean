module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornApprox

/-!
# Uniform estimates of all approximating velocity gradients

In Remark 4 of `sec:conclude`, the sharp Korn estimate on each
spatial slice integrates over each finite time interval and gives
a single bound independent of the horizon and mollification scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

open Averaging LerayAveraging

variable {u : Field} {S : MatrixField} {U B : ℝ}

/-- Integrating the matrix energy first in position gives the space-time energy. -/
theorem matrix_fubini (h : ∀ i j, MemLp (S i j) 2 (slab U)) :
    IntegrableOn (matrixSlice S) (Icc 0 U) ∧
      (∫ t in Icc 0 U, matrixSlice S t) = ∫ z, matrixSq S z ∂slab U := by
  have hi (i j : Fin 3) : IntegrableOn (fun t => ∫ x, S i j (t,x) ^ 2) (Icc 0 U) :=
    (h i j).integrable_sq.integral_prod_left
  have hj (i : Fin 3) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun t => ∑ j, ∫ x, S i j (t,x) ^ 2) (Icc 0 U) :=
    integrable_finsetSum _ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ hj,?_⟩
  unfold matrixSlice
  rw [integral_finsetSum _ hj,(matrix_integral h).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => (integral_prod _ (h i j).integrable_sq).symm

/-- Averaging the stress cannot increase its norm. -/
theorem Data.average_bound (h : Data u S B) (hU : 0 ≤ U) (n : ℕ) :
    (∀ i j, MemLp (average (kernel n) S i j) 2 (slab U)) ∧
      (∫ z, matrixSq (average (kernel n) S) z ∂slab U) ≤ ∫ z, matrixSq S z ∂slab U := by
  have hc (i j) := contraction (h.stress_meas i j) (h.stress_mem i j U hU) n
  have hi : ∀ i j, MemLp (average (kernel n) S i j) 2 (slab U) := fun i j => (hc i j).1
  refine ⟨hi,?_⟩
  rw [(matrix_integral hi).2, (matrix_integral fun i j => h.stress_mem i j U hU).2]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hc i j).2

/-- The smooth Korn bound on a whole time slab. -/
theorem Data.integrated (h : Data u S B) (hU : 0 ≤ U) (n : ℕ) :
    8 * (∫ z, matrixSq (trial (kernel n) u) z ∂slab U) ≤ ∫ z, matrixSq S z ∂slab U := by
  have h₁ := matrix_fubini (h.trial_mem (kernel_test n) hU)
  have h₂ := matrix_fubini (h.average_bound hU n).1
  refine le_trans ?_ (h.average_bound hU n).2
  rw [← h₁.2, ← h₂.2, ← integral_const_mul]
  exact integral_mono_ae (h₁.1.const_mul _) h₂.1 (h.slice_bound (kernel_test n) hU)

/-- The approximating derivatives are uniformly bounded on the entire future. -/
theorem Data.uniform (h : Data u S B) (n : ℕ) (i j : Fin 3) :
    MemLp (trial (kernel n) u i j) 2 future ∧
      (∫ z, trial (kernel n) u i j z ^ 2 ∂future) ≤ B / 8 := by
  refine future_bound fun U hU => ?_
  have hi := h.trial_mem (kernel_test n) hU
  refine ⟨hi i j,(integral_mono (hi i j).integrable_sq
    (matrix_integral hi).1 (entry_sq_le _ i j)).trans ?_⟩
  linarith only [(h.integrated hU n).trans (h.stress_bound U hU)]

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
