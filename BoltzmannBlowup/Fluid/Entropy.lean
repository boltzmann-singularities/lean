module

public import BoltzmannBlowup.Fluid.Basic

/-!
# Relative entropy with respect to the uniform gas

This is the relative entropy in `eq:BE`, §1 of the fluid manuscript.
The subtraction takes place before integrating in space.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid

/-- Entropy density relative to the centred Maxwellian. -/
def entropyTerm (v : Vel) (a : ℝ) : ℝ := a * Real.log (a / M v) - a + M v

/-- Relative entropy on the whole space. -/
def entropy (f : Vel → Vel → ℝ) : ℝ :=
  ∫ z : Phase, entropyTerm z.2 (f z.1 z.2) ∂volume.prod volume

end BoltzmannBlowup.Fluid
