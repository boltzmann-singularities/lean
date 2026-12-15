module

public import BoltzmannBlowup.Fluid.Capped.Basic
public import BoltzmannBlowup.Fluid.Renormalized.Basic

/-!
# Entropy production and weak equations for the capped approximation

Remark 4, `sec:conclude`. The local factor depending on the density
multiplies the whole collision operator in `eq:BE`. It appears inside
the spatial integral of the dissipation and in the normalised kinetic
source. The velocity integral in the mass equation is unchanged.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

/-- Entropy production at each pair and position, prior to division by ε². -/
def production (n : ℝ) (F : Gas) (t : ℝ) (z : Vel × Vel × CollisionSpace) :=
  factor n (rho F t z.1) * Moments.production (F t z.1) z.2

/-- Capped entropy dissipation with the factor local to the collision pair. -/
def dissipation (n : ℝ) (F : Gas) (t : ℝ) :=
  ∫ z, production n F t z ∂volume.prod (volume.prod collisionMeasure)

/-- Collision term in the normalised equation before division by ε². -/
def normalizedSource (n : ℝ) (γ : ℝ → ℝ) (F : Gas) (t : ℝ) (z : Phase) :=
  factor n (rho F t z.1) * Renormalized.source γ F t z

/-- Time-interval kinetic equation for the capped approximation. -/
def Kinetic (ε n S U : ℝ) (Γ γ : ℝ → ℝ) (F : Gas) (φ : ℝ × Phase → ℝ) :=
  Renormalized.Balance S U
    (fun t z => Renormalized.normalized Γ F t z * φ (t,z))
    (fun t z => Renormalized.normalized Γ F t z * Renormalized.transport ε φ t z +
      (ε^2)⁻¹ * normalizedSource n γ F t z * φ (t,z))

end BoltzmannBlowup.Fluid.Capped
