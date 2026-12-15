module

public import BoltzmannBlowup.Fluid.CompactProfile.Matrix
public import BoltzmannBlowup.Fluid.Rough.Paths

/-!
# The Euclidean matrix norm in the matching condition

For Theorem 1 (iii), `eq:match`, the norm `full` adds the L⁶ norm
of the field to the L² norm of its gradient matrix. The identity
`homogeneous_integral` displays all nine entries. We use the
comparison in `CompactProfile.Tensor` to prove `tendsto_full_iff`.
Theorem `tendsto_graph` also gives convergence of the corresponding
elements in the Banach space `CompactProfile.MatrixX`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.MatrixNorm

open Rough CompactProfile

variable {A : Data} {T : ℝ}

/-- Squared Frobenius norm of the spatial gradient at a point. -/
theorem tensor_entries (D : Columns) (x : Vel) :
    ‖tensor D x‖ ^ 2 = ∑ i, ∑ j, (D i x j) ^ 2 := by
  rw [tensor_sq (0,D)]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- The L² matrix norm is the square root of the integral of the
sum of squares of all nine partial derivatives. -/
theorem homogeneous_integral (ha : FiniteX A) :
    homogeneous A.2 = Real.sqrt (∫ x, ∑ i, ∑ j, (A.2 i x j) ^ 2) := by
  simp_rw [← tensor_entries]
  rw [← l2_squared (tensor_mem ha), Real.sqrt_sq ENNReal.toReal_nonneg]
  rfl

/-- The sum norm of X with the Euclidean matrix convention in the
homogeneous Sobolev seminorm. -/
def full (A : Data) : ℝ :=
  (eLpNorm A.1 6 volume).toReal + homogeneous A.2

/-- The representative formula agrees with the norm on the closed
weak derivative graph. -/
theorem norm_matrixX (ha : FiniteX A) (hw : Weak A) :
    ‖changeNorm.symm (ofWeak A ha hw)‖ = full A :=
  matrix_norm ha hw

/-- Nonnegativity of the Euclidean version of the X norm. -/
theorem full_nonneg (A : Data) : 0 ≤ full A :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Replacing the sum of column norms by the matrix norm decreases
the X norm. -/
theorem full_le_size (ha : FiniteX A) : full A ≤ size A :=
  add_le_add le_rfl (homogeneous_le_grad ha)

/-- The change of norm loses at most a factor of √3. -/
theorem size_le_full (ha : FiniteX A) : size A ≤ Real.sqrt 3 * full A := by
  rw [size, full, mul_add]
  exact add_le_add (le_mul_of_one_le_left ENNReal.toReal_nonneg
    (by norm_num : 1 ≤ Real.sqrt 3)) (grad_le_homogeneous ha)

/-- Convergence to zero is equivalent in the two norm conventions for
families with eventually finite norms. -/
theorem tendsto_full_iff {α : Type*} {l : Filter α} {a : α → Data}
    (hm : ∀ᶠ t in l, FiniteX (a t)) :
    Tendsto (fun t => full (a t)) l (𝓝 0) ↔ Tendsto (fun t => size (a t)) l (𝓝 0) := by
  constructor
  · intro h
    have hu := h.const_mul (Real.sqrt 3)
    rw [mul_zero] at hu
    exact squeeze_zero' (.of_forall fun _ => size_nonneg _) (hm.mono fun _ ht => size_le_full ht) hu
  · exact fun h => squeeze_zero' (.of_forall fun _ => full_nonneg _)
      (hm.mono fun _ ht => full_le_size ht) h

/-- Convergence in the Banach space of fields with weak gradient in L².
The representative of every velocity and gradient column is specified
throughout the physical time interval. -/
theorem tendsto_graph {a : ℝ → Data} (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, FiniteX (a t) ∧ Weak (a t))
    (hl : Tendsto (fun t => full (a t)) (𝓝[<] T) (𝓝 0)) :
    ∃ g : ℝ → MatrixX, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      (g t).val.fst =ᵐ[volume] (a t).1 ∧ ∀ i, (g t).val.snd i =ᵐ[volume] (a t).2 i := by
  classical
  let g : ℝ → MatrixX := fun t => if ht : t ∈ Ico 0 T then
    changeNorm.symm (ofWeak (a t) (hm t ht).1 (hm t ht).2) else 0
  refine ⟨g,tendsto_zero_iff_norm_tendsto_zero.mpr (hl.congr' ?_),?_⟩
  · filter_upwards [eventually_time hT] with t ht
    rw [show g t = _ from dite_eq_left ht, norm_matrixX]
  · intro t ht
    rw [show g t = _ from dite_eq_left ht]
    exact ⟨(hm t ht).1.value.coeFn_toLp,fun i => ((hm t ht).1.column i).coeFn_toLp⟩

end BoltzmannBlowup.Fluid.MatrixNorm
