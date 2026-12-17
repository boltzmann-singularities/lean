module

public import Boltzmann.Angular.Area.Band
public import Boltzmann.Collision.Polar
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Surface area as an angular integral

Section 1, `eq:boltz`. We identify ordinary surface area with the
product of the polar angular density 2π sin θ and the probability law
in the azimuth. This establishes the normalisation before inserting
the folded collision kernel.

Equation (1.1) (`eq:boltz`). See `Area.polar` and `Area.lintegral_sphere`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Filter
open scoped ENNReal Real RealInnerProductSpace

variable {e : Vel}

/-- The cosine and the azimuth are independent. -/
theorem map_coordinates (he : ‖e‖ = 1) :
    (azimuth 0).map (coordinates e) = latitude.prod (azimuth e) := by
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply (measurable_coordinates e) (hS.prod hT), Measure.prod_prod]
  have h := congrArg (fun ν : Measure Vel => ν T) (projected_eq he hS)
  rw [projected, Measure.map_apply (measurable_tangentDir_left e) hT, band,
    Measure.restrict_apply (hT.preimage (measurable_tangentDir_left e)), smul_apply,
    smul_eq_mul, inter_comm] at h
  exact h

/-- Conversely, the product of these two laws gives the uniform sphere law. -/
theorem map_direction (he : ‖e‖ = 1) :
    (latitude.prod (azimuth e)).map (direction e) = azimuth 0 := by
  rw [← map_coordinates he, Measure.map_map (measurable_direction e) (measurable_coordinates e)]
  have h : direction e ∘ coordinates e =ᵐ[azimuth 0] id :=
    (ae_azimuth 0).mono fun _ hz => direction_coordinates he hz.1
  rw [Measure.map_congr h, Measure.map_id]

/-- The angle change of variables on the whole interval. -/
theorem lintegral_cos (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Icc (-1 : ℝ) 1, g x) =
      ∫⁻ θ in Icc (0 : ℝ) π, ENNReal.ofReal (Real.sin θ) * g (Real.cos θ) := by
  have him : Real.cos '' Icc 0 π = Icc (-1 : ℝ) 1 := Real.cosPartialEquiv.image_source_eq_target
  rw [← him]
  simpa only [neg_neg] using
    lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Icc
      (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) Real.strictAntiOn_cos.antitoneOn g

/-- A unit vector with polar angle θ and azimuth ω in the orthogonal plane. -/
def polar (e : Vel) (θ : ℝ) (ω : Vel) : Vel :=
  Real.cos θ • e + Real.sin θ • ω

/-- Spherical polar integration for arbitrary measurable nonnegative
observables. It does not require integrability of the untruncated kernel. -/
theorem lintegral_sphere (he : ‖e‖ = 1) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z.val ∂(volume : Measure Vel).toSphere) =
      ∫⁻ θ in Icc (0 : ℝ) π, ENNReal.ofReal (2 * π * Real.sin θ) *
        (∫⁻ ω, F (polar e θ ω) ∂azimuth e) := by
  rw [← lintegral_map hF measurable_subtype_coe, map_sphere_azimuth,
    lintegral_smul_measure, smul_eq_mul, ← map_direction he, lintegral_map hF (measurable_direction e),
    lintegral_prod (fun z => F (direction e z)) (hF.comp (measurable_direction e)).aemeasurable,
    latitude, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show 4 * π * (1/2) = 2 * π by ring,
    lintegral_cos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  simp only [direction, polar, ← Real.sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2, ← mul_assoc,
    ← ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity)]

end Boltzmann.Area
