module

public import BoltzmannBlowup.Fluid.LerayEntropy.MacroEnergy
public import BoltzmannBlowup.Fluid.Space.Cutoff

/-!
# Renormalized moments for the limiting momentum balance

For Remark 4 in `sec:conclude`, moments of the rescaled gas
use a density cutoff agreeing to second order at equilibrium
and a velocity cutoff at the inverse fourth root of the Knudsen number.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Dynamic

open Energy Expansion Averaging LerayAveraging

/-- Centered rational renormalization, flat to second order relative to the identity. -/
def beta (s : ℝ) := (16/3:ℝ) * (s / (1+s))^3 - 2/3

/-- Its derivative, equal to one at equilibrium. -/
def gamma (s : ℝ) := 16*s^2 / (1+s)^4

/-- Reciprocal of the cutoff radius. -/
def scale (ε : ℝ) := Real.sqrt (Real.sqrt ε)

/-- Smooth truncation in velocity. -/
def cutoff (ε : ℝ) (v : Vel) := unitCut (scale ε • v)

/-- Momentum collision invariant. -/
def coord (j : Fin 3) (v : Vel) : ℝ := v j

/-- Pressure collision invariant. -/
def energy (v : Vel) : ℝ := ‖v‖^2 / 3

/-- The scalar pressure fluctuation in terms of the square-root perturbation. -/
def pressure (h : Gas) (t : ℝ) (x : Vel) :=
  ∫ v, 2 * sqrtM v * h t x v * energy v

/-- Scaled, normalized moment of the collision invariant. -/
def moment (ε : ℝ) (F : Gas) (W : Vel → ℝ) (z : ST) :=
  (∫ v, Renormalized.normalized beta F z.1 (z.2,v) * (W v * cutoff ε v)) / ε

/-- Scaled flux in spatial direction i. -/
def transport (ε : ℝ) (F : Gas) (W : Vel → ℝ) (i : Fin 3) (z : ST) :=
  (∫ v, Renormalized.normalized beta F z.1 (z.2,v) * ((v i * W v) * cutoff ε v)) / ε^2

/-- Defect of the local conservation equation. -/
def defect (ε : ℝ) (F : Gas) (W : Vel → ℝ) (z : ST) :=
  (∫ v, Renormalized.source gamma F z.1 (z.2,v) * (W v * cutoff ε v)) / ε^3

end BoltzmannBlowup.Fluid.LerayEntropy.Dynamic
