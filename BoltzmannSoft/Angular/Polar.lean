module

public import BoltzmannSoft.Collision.Operator
public import BoltzmannSoft.Angular.Euclidean
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar decomposition in velocity space

Section 1.1, `eq:be` (1.1), and §2.1, `eq:shell` (2.2). The angular measure is
dσ/(4π). Theorems `sphere_area`, `scattering_probability` and
`velocity_lintegral_polar` give the exact normalisation and polar density. Adapted
from the focusing formalisation, Conservation.Polar.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannSoft

/-- Surface area of the velocity unit sphere. -/
theorem sphere_area :
    (volume : Measure Vel).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, show Module.finrank ℝ Vel = 3 by simp [Vel],
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

/-- The normalisation in the collision operator is exactly `dσ/(4π)`. -/
instance scattering_probability : IsProbabilityMeasure scattering where
  measure_univ := by
    rw [scattering, smul_apply, smul_eq_mul, sphere_area]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top

/-- Tonelli in polar coordinates, with the radius as the outer variable. -/
theorem velocity_lintegral_polar {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ ω, F (r.val • ω.val) ∂(volume : Measure Vel).toSphere
      ∂Measure.volumeIoiPow 2 :=
  Isotropy.lintegral_polar hF

end BoltzmannSoft
