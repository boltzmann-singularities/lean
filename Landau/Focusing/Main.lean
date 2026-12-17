module

public import Landau.Focusing.Cusp
public import Landau.Singularity.MixedLimit
public import Landau.Uniqueness.Main

/-!
# The three singularity laws

The final mixed derivative limit in §4.5 applies in the region needed
for time integration and on the shrinking segment. The symmetry input
comes from uniqueness. The same second-velocity-derivative coefficient
therefore governs (1.5) (`eq:sing`) and (1.6) (`eq:cusp`).
-/

@[expose] public section
noncomputable section

namespace Landau
open Singularity Focusing

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- The limit in the twice-differentiated equation, in the precise region
used in the time integration. -/
theorem Controlled.curvatureLimit (hg : Controlled ε C g) : CurvatureLimit ε g := by
  intro α l t x ht hx
  exact tendsto_mixed_rhs hg hg.rotation ht (x := x) hx 0

/-- Time derivative, spatial Hessian and cusp, with a common coefficient. -/
theorem Controlled.focusingLaws (hg : Controlled ε C g) :
    FocusingLaws ε (c g) (physical ε g) (focusTrace ε g) where
  time := time_law hg hg.rotation
  space := space_law hg hg.rotation hg.curvatureLimit
  cusp := cusp_law hg hg.rotation hg.curvatureLimit

end Landau
