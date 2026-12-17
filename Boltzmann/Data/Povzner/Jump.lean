module

public import Boltzmann.Collision.Operator

/-!
# The pair increment for moments

The proof of `eq:mom` (5.1) in §5 uses the weak form of the collision operator.
The folded angular law is parametrised by the half-angle tangent, with the
azimuthal average performed first.

The functions `jump` and `angularJump` give the pointwise increment and its
angular integral.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory

/-- Change of the sum of the values of the observable under an elastic collision. -/
def jump (ψ : Vel → ℝ) (v w : Vel) (ρ : ℝ) (ω : Vel) : ℝ :=
  let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
  ψ (postV v w σ) + ψ (postW v w σ) - (ψ v + ψ w)

/-- Pair increment integrated first over the azimuth and then the angular measure. -/
def angularJump (μ : Measure ℝ) (ψ : Vel → ℝ) (v w : Vel) : ℝ :=
  ∫ ρ, (∫ ω, jump ψ v w ρ ω ∂azimuth (v - w)) ∂μ

end Boltzmann.Povzner
