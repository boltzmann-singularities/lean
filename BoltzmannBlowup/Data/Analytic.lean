module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The velocity weight

The weight V in the moment norms of Theorem 1 (`th:main`) and the
transported bounds of §3.4 (`eq:data`) is positive and real analytic.
Writing its square in terms of the squared Euclidean norm also covers
the zero velocity.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace BoltzmannBlowup

/-- The bracket stays strictly positive even at velocity zero. -/
theorem bracket_pos (v : Vel) : 0 < bracket v := by
  unfold bracket
  positivity

/-- Analyticity of the velocity bracket on Euclidean three-space. -/
theorem bracket_contDiff : ContDiff ℝ ω bracket := by
  have hs : ContDiff ℝ ω (fun v : Vel => 1 + ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact hs.sqrt (fun v => (show 0 < 1 + ‖v‖ ^ 2 by positivity).ne')

end BoltzmannBlowup
