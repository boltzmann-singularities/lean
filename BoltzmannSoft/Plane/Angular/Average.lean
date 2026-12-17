module

public import BoltzmannSoft.Plane.Angular.Normalisation
public import BoltzmannSoft.Plane.Angular.Radial
public import BoltzmannSoft.Angular.Law

/-!
# Uniform angular estimates for the two velocity shifts

Remark 4 on dimension two. Section 2.1, `eq:shell` (2.2) and `eq:shift` (2.3). The
joint distribution `angularLaw` of the incoming and scattered axes is invariant
under simultaneous rotations. Specialising the dimension-independent law to the
given angular density, `lintegral_angular_average_le` reduces the estimate to
uniform direction averages at fixed lengths.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- The normalised cutoff kernel as a rotation-invariant law. -/
def scatteringLaw (k : Kernel) : Isotropy.Law 2 where
  marginal := scattering
  probability := scattering_probability
  preserving := rotateDir_preserving
  weight := angularWeight k
  measurable := measurable_angularWeight k
  unit := lintegral_angularWeight k
  rotate := angularWeight_rotate k

/-- Joint distribution of incoming and scattered axes. -/
def angularLaw (k : Kernel) : Measure (Dir × Dir) := Isotropy.angularLaw (scatteringLaw k)

/-- Integral under the joint law written as an iterated integral. -/
theorem angularLaw_lintegral (k : Kernel) {f : Dir × Dir → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂angularLaw k) =
      ∫⁻ e : Dir, ∫⁻ σ, ENNReal.ofReal (angularWeight k e.val σ) * f (e, σ)
        ∂scattering ∂scattering :=
  Isotropy.angularLaw_lintegral (scatteringLaw k) hf

/-- The normalisation of b makes this a probability measure. -/
instance angularLaw_probability (k : Kernel) : IsProbabilityMeasure (angularLaw k) :=
  Isotropy.angularLaw_probability (scatteringLaw k)

/-- Simultaneous rotations of both axes preserve their joint law. -/
theorem angularLaw_preserving (k : Kernel) (R : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving (Prod.map (rotateDir R) (rotateDir R)) (angularLaw k) (angularLaw k) :=
  Isotropy.angularLaw_preserving (scatteringLaw k) R

/-- In the shell average, any equivariant displacement of length at
most one may be averaged as a random radius times a uniform direction.
In particular this applies to each of (e−σ)/2 and (e+σ)/2. -/
theorem lintegral_angular_average_le (k : Kernel)
    {F : Vel → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞}
    (h : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → (∫⁻ ω : Dir, F (c • ω.val) ∂scattering) ≤ C)
    {δ : Dir → Dir → Vel} (hm : Measurable (Function.uncurry δ))
    (he : ∀ (R : Vel ≃ₗᵢ[ℝ] Vel) (e σ : Dir), δ (rotateDir R e) (rotateDir R σ) = R (δ e σ))
    (hδ : ∀ e σ, ‖δ e σ‖ ≤ 1) :
    (∫⁻ e : Dir, ∫⁻ σ : Dir, ENNReal.ofReal (angularWeight k e.val σ) * F (δ e σ)
      ∂scattering ∂scattering) ≤ C :=
  Isotropy.lintegral_angular_average_le (scatteringLaw k) hF h hm he hδ

end BoltzmannSoft.Plane
