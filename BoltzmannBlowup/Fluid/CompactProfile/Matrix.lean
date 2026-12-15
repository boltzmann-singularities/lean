module

public import BoltzmannBlowup.Fluid.CompactProfile.Tensor

/-!
# The Euclidean tensor convention for the profile Banach space

In `eq:profile` the homogeneous norm can be taken to be the L²
norm of the full Euclidean matrix of gradient entries. This gives a
second closed derivative graph with exactly that norm. The natural
maps in both directions preserve velocity and all three gradient
columns and are continuous.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- The Hilbert sum of the three spaces of L² derivative columns. -/
abbrev MatrixColumns := PiLp 2 (fun _ : Idx => Lp Vel 2 (volume : Measure Vel))

/-- L⁶ and the Hilbert sum of the three L² columns, with sum norm. -/
abbrev MatrixAmbient := WithLp 1 (Lp Vel 6 (volume : Measure Vel) × MatrixColumns)

/-- Changing the norm on the finite product does not change its topology. -/
def columnsEquiv : MatrixColumns ≃L[ℝ] Derivatives :=
  (PiLp.continuousLinearEquiv 2 ℝ _).trans (PiLp.continuousLinearEquiv 1 ℝ _).symm

/-- The equivalent ambient spaces, via the identity on representatives. -/
def matrixEquiv : MatrixAmbient ≃L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).trans
    (((ContinuousLinearEquiv.refl ℝ _).prodCongr columnsEquiv).trans
      (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm)

/-- The weak derivative graph with the Euclidean convention. -/
def matrixGraph : Submodule ℝ MatrixAmbient := graph.comap matrixEquiv.toLinearMap

/-- Closedness of the weak derivative constraints in the tensor norm. -/
theorem matrixGraph_closed : IsClosed (matrixGraph : Set MatrixAmbient) :=
  graph_closed.preimage matrixEquiv.continuous

/-- X with the sum of the L⁶ norm and the L² norm of the gradient matrix. -/
abbrev MatrixX := ↥matrixGraph

/-- Completeness for the Euclidean tensor convention. -/
instance completeMatrixX : CompleteSpace MatrixX :=
  completeSpace_coe_iff_isComplete.mpr matrixGraph_closed.isComplete

/-- Changing the norm in reverse keeps the same weak derivative graph. -/
theorem inverse_mem_matrixGraph (z : X) : matrixEquiv.symm z.val ∈ matrixGraph := by
  change matrixEquiv (matrixEquiv.symm z.val) ∈ graph
  rw [matrixEquiv.apply_symm_apply]
  exact z.property

/-- Canonical identification of the two versions of X. -/
def changeNorm : MatrixX ≃L[ℝ] X where
  toFun z := ⟨matrixEquiv z.val,z.property⟩
  invFun z := ⟨matrixEquiv.symm z.val,inverse_mem_matrixGraph z⟩
  left_inv z := Subtype.ext (matrixEquiv.symm_apply_apply z.val)
  right_inv z := Subtype.ext (matrixEquiv.apply_symm_apply z.val)
  map_add' z w := Subtype.ext (matrixEquiv.map_add z.val w.val)
  map_smul' c z := Subtype.ext (matrixEquiv.map_smul c z.val)
  continuous_toFun := (matrixEquiv.continuous.comp continuous_subtype_val).subtype_mk
    (fun z => z.property)
  continuous_invFun := (matrixEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk
    inverse_mem_matrixGraph

/-- Euclidean column norm of an L² gradient is precisely the homogeneous
tensor norm of its representative. -/
theorem matrix_columns_norm {A : Data} (ha : FiniteX A) :
    ‖(matrixEquiv.symm (pair A ha)).snd‖ = homogeneous A.2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ homogeneous A.2 from ENNReal.toReal_nonneg)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,homogeneous_sq ha]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℝ => a ^ 2)
    (Lp.norm_toLp (A.2 i) (ha.column i))

/-- Exact norm formula for the Banach space used in the manuscript. -/
theorem matrix_norm {A : Data} (ha : FiniteX A) (hw : Weak A) :
    ‖changeNorm.symm (ofWeak A ha hw)‖ =
      (eLpNorm A.1 6 volume).toReal + homogeneous A.2 := by
  change ‖matrixEquiv.symm (pair A ha)‖ = _
  rw [WithLp.prod_norm_eq_of_L1,matrix_columns_norm]
  exact congrArg (· + homogeneous A.2) (Lp.norm_toLp A.1 ha.value)

end BoltzmannBlowup.Fluid.CompactProfile
