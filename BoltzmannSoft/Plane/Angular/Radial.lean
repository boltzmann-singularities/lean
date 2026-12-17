module

public import BoltzmannSoft.Plane.Angular.Rotation
public import BoltzmannSoft.Angular.Isotropy

/-!
# Randomising the direction of an isotropic vector

Remark 4 on dimension two. Section 2.1, `eq:shell` (2.2) and `eq:shift` (2.3).
Theorem `lintegral_radial_average` applies the characteristic-function argument of
`Angular.Isotropy` to the normalised scattering measure. A rotation-invariant
measure may be integrated by sampling the length and an independent uniform
direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace BoltzmannSoft.Plane

/-- A finite invariant measure can be integrated by first sampling the
length and then choosing a direction independently. This includes a
possible atom at the origin. -/
theorem lintegral_radial_average {μ : Measure Vel} [IsFiniteMeasure μ]
    (h : ∀ R : Vel ≃ₗᵢ[ℝ] Vel, MeasurePreserving R μ μ)
    {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂μ) = ∫⁻ x, ∫⁻ ω, F (‖x‖ • ω.val) ∂scattering ∂μ :=
  Isotropy.lintegral_radial_average rotateDir_preserving h hF

end BoltzmannSoft.Plane
