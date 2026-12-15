module

public import BoltzmannBlowup.Fluid.Rough.Compatibility
public import BoltzmannBlowup.Fluid.Rough.Transfer
public import BoltzmannBlowup.Fluid.Conclusion.Diagonal

/-!
# Independent rough profiles

Remark 2 after `th:main`, with independent solenoidal targets allowed
to have only weak spatial gradients in `eq:profile`. For both singular
families the current approximates the chosen rough profile in X. The
bounded-density family also approximates it in local H¹ after division
by density.

Remark 2 after Theorem 1. Main declaration
`independent_rough`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

/-- Remark 2 for any field with weak spatial derivatives satisfying the
profile hypothesis. The gradient representatives enter only in the
description of the target and the weak norms of the errors. -/
theorem independent_rough {T : ℝ} {u w : Field} {dw : Rough.Gradient} (hT : 0 < T)
    (hu : NS T u) (hw : RoughProfile T w dw) : RoughConclusion T u w dw := by
  obtain ⟨_, h⟩ := exists_diagonal hT hu (Rough.regular_profile hT hw)
  exact Rough.transfer hT hw (h.conclusion hT hu)

end BoltzmannBlowup.Fluid
