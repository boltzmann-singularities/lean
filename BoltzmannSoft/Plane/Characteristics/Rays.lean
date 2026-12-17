module

public import BoltzmannSoft.Plane.Angular.Normalisation
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Radial and angular variables in the plane

For the gain part of `eq:shell` (2.2) and `eq:shift` (2.3), §2.1,
`radialAverage_integral` and `collision_radialAverage` reduce an estimate
with two correlated directions to integrals along rays. These identities
use nonnegative integrands, so they apply before integrability is known.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannSoft.Plane.LineEstimate

/-- The strictly positive radii in the polar decomposition. -/
abbrev radii := Ioi (0 : ℝ)

/-- Radial measure, with the area of the sphere included. -/
abbrev radiusMeasure : Measure radii :=
  ENNReal.ofReal (2 * Real.pi) • Measure.volumeIoiPow 1

private theorem polar {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u) =
      ∫⁻ e : Dir, ∫⁻ r : radii, F (r.val • e.val) ∂radiusMeasure ∂scattering := by
  have hm : Measurable (Function.uncurry
      (fun (r : radii) (e : Dir) => F (r.val • e.val))) := hF.comp (by fun_prop)
  rw [velocity_lintegral_polar hF, lintegral_lintegral_swap hm.aemeasurable]
  simp only [scattering, radiusMeasure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, one_mul]

private theorem polar_norm (r : radii) (e : Dir) : ‖r.val • e.val‖ = r.val := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  rw [norm_smul, Real.norm_of_nonneg r.property.le, he, mul_one]

private theorem polar_angle (k : Kernel) (r : radii) (e σ : Dir) :
    angularWeight k (r.val • e.val) σ = angularWeight k e.val σ := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  rw [angularWeight, angularWeight, polar_norm, inv_smul_smul₀ r.property.ne', he, inv_one, one_smul]

/-- Integral along one ray, with the surface area absorbed into the radial measure. -/
def radialAverage (F : ℝ × Vel → ℝ≥0∞) (y : Vel) : ℝ≥0∞ :=
  ∫⁻ r : radii, F (r.val, r.val • y) ∂radiusMeasure

/-- The average along rays is measurable as a function of the direction. -/
theorem radialAverage_measurable {F : ℝ × Vel → ℝ≥0∞} (hF : Measurable F) :
    Measurable (radialAverage F) := by
  have hm : Measurable (fun z : Vel × radii => F (z.2.val, z.2.val • z.1)) :=
    hF.comp (by fun_prop)
  exact hm.lintegral_prod_right' (ν := radiusMeasure)

/-- The integral of the ray averages over directions with fixed length c. -/
theorem radialAverage_integral {F : ℝ × Vel → ℝ≥0∞} (hF : Measurable F) (c : ℝ) :
    (∫⁻ ω, radialAverage F (c • ω.val) ∂scattering) = ∫⁻ u : Vel, F (‖u‖, c • u) := by
  have hm : Measurable (fun u : Vel => F (‖u‖, c • u)) := hF.comp (by fun_prop)
  rw [polar hm]
  simp only [radialAverage, polar_norm, smul_comm c]

/-- A positively homogeneous displacement depends on the radius only
through rescaling. The angular weight has degree zero. -/
theorem collision_radialAverage (k : Kernel) (v : Vel) {F : ℝ × Vel → ℝ≥0∞}
    (hF : Measurable F) {D : Vel → Dir → Vel} (hm : Measurable (Function.uncurry D))
    (hD : ∀ (r : ℝ), 0 < r → ∀ (e σ : Dir), D (r • e.val) σ = r • D e.val σ) :
    (∫⁻ z, ENNReal.ofReal (angularWeight k (v - z.1) z.2) *
      F (‖v - z.1‖, D (v - z.1) z.2) ∂collisionMeasure) =
    ∫⁻ e : Dir, ∫⁻ σ : Dir, ENNReal.ofReal (angularWeight k e.val σ) *
      radialAverage F (D e.val σ) ∂scattering ∂scattering := by
  let G := fun z : CollisionSpace =>
    ENNReal.ofReal (angularWeight k z.1 z.2) * F (‖z.1‖, D z.1 z.2)
  have hG : Measurable G := (measurable_angularWeight k).ennreal_ofReal.mul
    (hF.comp (measurable_fst.norm.prodMk hm))
  have hGv : Measurable (fun z : CollisionSpace => G (v - z.1, z.2)) :=
    hG.comp (show Measurable (fun z : CollisionSpace => (v - z.1, z.2)) by fun_prop)
  change (∫⁻ z : CollisionSpace, G (v - z.1, z.2) ∂(volume : Measure Vel).prod scattering) = _
  rw [lintegral_prod _ hGv.aemeasurable,
    lintegral_sub_left_eq_self (fun u => ∫⁻ σ, G (u,σ) ∂scattering) v,
    polar (hG.lintegral_prod_right' (ν := scattering))]
  refine lintegral_congr fun e => ?_
  have hsw : Measurable (Function.uncurry
      (fun (r : radii) (σ : Dir) => G (r.val • e.val, σ))) := hG.comp (by fun_prop)
  rw [lintegral_lintegral_swap hsw.aemeasurable]
  refine lintegral_congr fun σ => ?_
  simp only [G, polar_angle, polar_norm, hD _ (Subtype.property _), radialAverage]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end BoltzmannSoft.Plane.LineEstimate
