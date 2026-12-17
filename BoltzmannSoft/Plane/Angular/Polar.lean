module

public import BoltzmannSoft.Plane.Collision.Operator
public import BoltzmannSoft.Angular.Euclidean
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar decomposition in velocity space

Remark 4 on dimension two. The planar analogue of §1.1, `eq:be` (1.1), uses
dσ/(2π). For `eq:shell` (2.2), `sphere_area` and `scattering_probability` give the
unit circular law, while `velocity_lintegral_polar` supplies the Jacobian r. The
constant kernel `AngularKernel.isotropic` is admissible.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- Surface area of the velocity unit sphere. -/
theorem sphere_area :
    (volume : Measure Vel).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, show Module.finrank ℝ Vel = 2 by simp [Vel],
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1

/-- The normalisation in the collision operator is exactly `dσ/(2π)`. -/
instance scattering_probability : IsProbabilityMeasure scattering where
  measure_univ := by
    rw [scattering, smul_apply, smul_eq_mul, sphere_area]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top

/-- Isotropic scattering is admissible also in the plane. -/
def AngularKernel.isotropic : AngularKernel where
  density := fun _ => 1
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  integral := by intro e; simp

/-- Tonelli in polar coordinates, with the radius as the outer variable. -/
theorem velocity_lintegral_polar {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ ω, F (r.val • ω.val) ∂(volume : Measure Vel).toSphere
      ∂Measure.volumeIoiPow 1 :=
  Isotropy.lintegral_polar hF

end BoltzmannSoft.Plane
