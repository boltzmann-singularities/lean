module

public import BoltzmannBlowup.Fluid.CompactProfile.Matrix

/-!
# Relative compactness with the Euclidean matrix norm

For `eq:profile`, we pass through a homeomorphism between the
observation path spaces. Compactness of the closure is invariant
under this change of norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- Literal relative compactness in C([1/4,4],X) for X with the
sum of the L⁶ velocity and L² Euclidean matrix gradient norms. -/
def MatrixCompact (T : ℝ) (w : Field) : Prop :=
  ∃ f : ↥(scaleRange T) → C(↥profileWindow,MatrixX),
    (∀ r s, (f r s).val.fst =ᵐ[volume] profilePath T w r.val s.val) ∧
    IsCompact (closure (range f))

/-- Postcomposition carries a relatively compact family of paths
to a relatively compact family. -/
theorem post_compact {E F I : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space F]
    {f : I → C(↥profileWindow,E)} (hc : IsCompact (closure (range f))) (e : C(E,F)) :
    IsCompact (closure (range fun r => e.comp (f r))) := by
  have hk := hc.image (ContinuousMap.continuous_postcomp e)
  apply hk.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hk.isClosed
  rintro _ ⟨r,rfl⟩
  exact mem_image_of_mem _ (subset_closure (mem_range_self r))

/-- The Euclidean matrix convention and column sum convention give
exactly the same compactness condition on the rescaled paths. -/
theorem matrix_compact_iff {T : ℝ} {w : Field} :
    MatrixCompact T w ↔ RelativeCompact T w := by
  constructor
  · rintro ⟨f,hf,hk⟩
    let e : C(MatrixX,X) := ⟨changeNorm,changeNorm.continuous⟩
    exact ⟨fun r => e.comp (f r),hf,post_compact hk e⟩
  · rintro ⟨f,hf,hk⟩
    let e : C(X,MatrixX) := ⟨changeNorm.symm,changeNorm.symm.continuous⟩
    exact ⟨fun r => e.comp (f r),hf,post_compact hk e⟩

end BoltzmannBlowup.Fluid.CompactProfile
