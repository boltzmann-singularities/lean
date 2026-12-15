module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-!
# Velocity space and the polynomial weight

In (1.1), `eq:BE`, position and velocity range over the same Euclidean
three-space. The weighted norms use the Japanese bracket ⟨v⟩.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup

/-- Three-dimensional position and velocity space with the Euclidean norm. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Time, position and velocity are separate arguments. -/
abbrev Gas := ℝ → Vel → Vel → ℝ

/-- Japanese bracket U. -/
def bracket (w : Vel) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)

end BoltzmannBlowup
