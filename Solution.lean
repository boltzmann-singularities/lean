module

public import Landau.ChallengeStatement.Main

/-!
# Theorem 1 and Remark 2 in the standalone statement

The definitions of `Challenge.lean` are imported through the library.
The statement of `manuscript` is identical to the standalone formulation
of `theo:main` and `rem:threshold`, with sharpness for `eq:data`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff Real RealInnerProductSpace SchwartzMap

namespace LandauChallenge

/-- The two labelled assertions of the manuscript and sharpness for (1.2). -/
theorem manuscript : KineticFocusing ∧ ExponentTwo ∧ Sharpness :=
  Landau.challenge_statement

end LandauChallenge
