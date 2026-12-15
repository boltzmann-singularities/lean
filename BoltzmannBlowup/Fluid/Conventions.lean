module

public import BoltzmannBlowup.Fluid.Basic
public import BoltzmannBlowup.Fluid.Space
public import BoltzmannBlowup.Fluid.Entropy

/-!
# Notation in the fluid manuscript

The uniform equilibrium extends over the whole space.
In (1.1), `eq:BE`, the Knudsen number ε sets both drift and collision
scales.

* A `Gas` is evaluated at time t, position x and velocity v. The ambient
  space `Vel` is Euclidean three-space. A `Phase` point is the pair (x,v).
  The variables range over the full spaces, with time constraints stated
  explicitly on the interval of each assertion.
* The spherical factor in `collisionMeasure` is probability measure.
  `Qplus` is the bilinear gain, `Q` includes the symmetrised loss,
  and `freeX` is free flight with the scaled velocity. `Y` is the
  position this flight reaches at the prescribed time T.
* `M` is the centred unit Maxwellian. `entropy` integrates the complete
  relative entropy density after subtracting the equilibrium terms.
  The weighted L¹ norm is `phaseNorm`, with velocity weight `bracket`
  raised to the indicated power. The statements supply integrability
  hypotheses whenever finiteness is required.
* `rho` is the density, `current` the complete velocity moment divided
  by ε. The first coordinate is `axis 0`. `ell` is the square root of
  the remaining time. In (1.3), `eq:match`, `rescale` multiplies both
  the argument and value of a vector field by a positive number.
  `xNorm` adds the L⁶ velocity norm to the sum of three L² column
  norms. The compact path formulation of `eq:profile` uses the L²
  norm of the whole Euclidean gradient.
* A Boolean selects the branch in Theorem 1(iv). The value false
  designates concentration, true the bounded density alternative.
  At a nonintegrable slice we state divergence by extended integrals.
  In particular a value of a totalised real integral alone makes no
  assertion about finiteness of that slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- The scaled current retains all three components of the velocity moment. -/
theorem current_moment {ε : ℝ} (hε : 0 < ε) (F : Gas) (t : ℝ) (x : Vel) :
    ε • current ε F t x = ∫ v, F t x v • v := by
  rw [current, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

end BoltzmannBlowup.Fluid
