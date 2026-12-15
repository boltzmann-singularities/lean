module

public import BoltzmannBlowup.Fluid.Mild.Basic
public import BoltzmannBlowup.Fluid.Moments.Basic
public import BoltzmannBlowup.Fluid.Perturb.Weight

/-!
# Spatial estimates for the perturbation and the attenuated packet

The estimates in `eq:control` require a transported weight on the
derivative of A and a polynomial tail for the derivative of R. The
comparison with free transport in `eq:error` gains a velocity power
in the derivative of the narrow part.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

/-- The coefficient of the free current in the comparison of §6. -/
def leading (ε T t : ℝ) := Real.exp ((T-t) / ε^2)

/-- Spatial estimates (5.3) and (6.1) for the compensated packet and its remainder. -/
structure Output (ε T : ℝ) (G H F : Gas) : Prop where
  /-- Differentiability of the full solution and the attenuated pulse, and the
  uniform bound for the spatial derivatives of the solution. -/
  spatial : Moments.Spatial ε T F (pulse ε T H F)
  /-- The derivative of A is controlled by the differentiated narrow profile. -/
  pulse_bound : ∃ C > (0:ℝ), ∀ i t, t ∈ Ico 0 T → ∀ x v,
    |Pulse.dx (pulse ε T H F) i t x v| ≤ C * narrow ε T decayQ t x v
  /-- The derivative of R has a pure velocity tail. -/
  remainder_bound : ∃ C > (0:ℝ), ∀ i t, t ∈ Ico 0 T → ∀ x v,
    |Pulse.dx (remainder ε T G H F) i t x v| ≤ C * bracket v ^ (-(7:ℝ)/2)
  /-- The derivative error in replacing the attenuated by the free packet. -/
  error : ∃ C > (0:ℝ), ∀ i t, t ∈ Ico 0 T → ∀ x v,
    |Pulse.dx (pulse ε T H F) i t x v - leading ε T t * Pulse.dx H i t x v| ≤
      C * (narrow ε T (decayQ + transportB) t x v + narrow ε T decayP t x v)

end BoltzmannBlowup.Fluid.Perturb
