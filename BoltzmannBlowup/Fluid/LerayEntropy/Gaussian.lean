module

public import BoltzmannBlowup.Fluid.LerayEntropy.Basic
public import BoltzmannBlowup.Fluid.Expansion.Modes

/-!
# Gaussian moments for the Leray energy

For Remark 4, `sec:conclude`, the limiting infinitesimal
Maxwellian and its heat and stress fluxes are paired in the
Maxwellian Gaussian measure. The radial Gaussian moments remove
any dependence on the orientation of the coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Expansion

/-- Fourth moment of speed in three dimensions. -/
theorem integral_norm_fourth : (∫ v : Vel, ‖v‖^4 * M v) = 15 := by
  simpa only [show (4:ℕ) = 2+2 by rfl,pow_add] using gaussian_fourth.integral

end BoltzmannBlowup.Fluid.LerayEntropy
