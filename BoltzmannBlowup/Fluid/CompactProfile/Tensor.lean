module

public import BoltzmannBlowup.Fluid.CompactProfile.Scaling
public import BoltzmannBlowup.Fluid.Space.Tails
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Euclidean gradient norm

For the nonvanishing condition in `eq:profile` one may use the
ordinary L² norm of the matrix of gradient columns, with Euclidean
length in each fiber. We relate this norm to the column sum norm by
the exact squared integral identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- A velocity gradient with the Euclidean tensor norm. -/
abbrev Tensor := PiLp 2 (fun _ : Idx => Vel)

/-- Assemble the gradient columns into a tensor-valued function. -/
def tensor (D : Columns) (x : Vel) : Tensor := WithLp.toLp 2 fun i => D i x

/-- The homogeneous H¹ seminorm with the Euclidean tensor convention. -/
def homogeneous (D : Columns) : ℝ := (eLpNorm (tensor D) 2 volume).toReal

variable {A : Data}

/-- At each spatial point, the squared tensor norm is the sum of
the squared Euclidean norms of the three gradient columns. -/
theorem tensor_sq (A : Data) (x : Vel) :
    ‖tensor A.2 x‖ ^ 2 = ∑ i, ‖A.2 i x‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

/-- Integrability of the square norm of a column. -/
theorem column_integrable (ha : FiniteX A) (i : Idx) :
    Integrable (fun x => ‖A.2 i x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (ha.column i).aestronglyMeasurable).mp (ha.column i)

/-- The tensor-valued weak gradient actually belongs to L². -/
theorem tensor_mem (ha : FiniteX A) : MemLp (tensor A.2) 2 volume := by
  have hm : AEMeasurable (fun x i => A.2 i x) volume :=
    AEMeasurable.of_eval fun i => (ha.column i).aemeasurable
  have ht : AEStronglyMeasurable (tensor A.2) volume :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hm.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm ht]
  simp_rw [tensor_sq]
  exact integrable_finsetSum _ (fun i _ => column_integrable ha i)

/-- A square integral computes the square of the real L² norm. -/
theorem l2_squared {E : Type*} [NormedAddCommGroup E] {u : Vel → E} (hu : MemLp u 2 volume) :
    (eLpNorm u 2 volume).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [real_eLpNorm_eq hu (by norm_num) (by norm_num),ENNReal.toReal_ofNat,
    ← one_div,← Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  simp only [Real.rpow_two]

/-- Exact relation between the two gradient conventions. -/
theorem homogeneous_sq (ha : FiniteX A) :
    homogeneous A.2 ^ 2 = ∑ i, (eLpNorm (A.2 i) 2 volume).toReal ^ 2 := by
  rw [homogeneous,l2_squared (tensor_mem ha)]
  simp_rw [tensor_sq]
  rw [integral_finsetSum _ (fun i _ => column_integrable ha i)]
  exact Finset.sum_congr rfl (fun i _ => (l2_squared (ha.column i)).symm)

/-- The Euclidean tensor convention is bounded by the sum convention. -/
theorem homogeneous_le_grad (ha : FiniteX A) : homogeneous A.2 ≤ grad A := by
  refine le_of_sq_le_sq ?_ (grad_nonneg _)
  rw [homogeneous_sq ha]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Conversely, the column sum is at most √3 times the Euclidean
tensor norm. -/
theorem grad_le_homogeneous (ha : FiniteX A) :
    grad A ≤ Real.sqrt 3 * homogeneous A.2 := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),homogeneous_sq ha]
  simpa [grad,Idx] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Idx => (1:ℝ)) (fun i => (eLpNorm (A.2 i) 2 volume).toReal)

end BoltzmannBlowup.Fluid.CompactProfile
