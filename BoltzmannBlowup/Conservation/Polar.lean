module

public import BoltzmannBlowup.Collision.Operator
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Replacing the incoming relative direction in §2.3

The scattering measure of (1.1), `eq:boltzmann`, is a probability measure.
In polar coordinates averaging over a fresh scattering direction
preserves the Lebesgue integral of any nonnegative measurable function.
No finite moment assumption is needed for this identity.

Main declarations `sphere_area`, `velocity_lintegral_polar` and
`lintegral_scattering_radial`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannBlowup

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
      ∂Measure.volumeIoiPow 2 := by
  have hp := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Vel - 1 = 2 by simp [Vel]] at hp
  let G := fun p : sphere (0 : Vel) 1 × Ioi (0 : ℝ) => F (p.2.val • p.1.val)
  have hm : Measurable G := hF.comp (by fun_prop)
  rw [← lintegral_prod_symm' G hm, ← hp.lintegral_comp hm]
  calc
    _ = ∫⁻ y : ({0}ᶜ : Set Vel), F y.val ∂((volume : Measure Vel).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = _ := by
      refine lintegral_congr (fun y => ?_)
      have h := congrArg Subtype.val ((homeomorphUnitSphereProd Vel).symm_apply_apply y)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h
      exact congrArg F h.symm

/-- Randomising the direction while keeping the relative speed unchanged
preserves extended integrals. Both sides may be infinite. -/
theorem lintegral_scattering_radial {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Vel, ∫⁻ σ, F (‖y‖ • σ.val) ∂scattering) = ∫⁻ y, F y := by
  have hm : Measurable (fun p : Vel × sphere (0 : Vel) 1 => F (‖p.1‖ • p.2.val)) :=
    hF.comp (by fun_prop)
  rw [velocity_lintegral_polar (hm.lintegral_prod_right' (ν := scattering)),
    velocity_lintegral_polar hF]
  refine lintegral_congr fun r => ?_
  have hr : 0 < r.val := r.property
  have hω (ω : sphere (0 : Vel) 1) : ‖r.val • ω.val‖ = r.val := by
    have h : ‖ω.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ω.property
    rw [norm_smul, h, mul_one, Real.norm_of_nonneg hr.le]
  simp only [hω]
  rw [lintegral_const, sphere_area, scattering, lintegral_smul_measure, smul_eq_mul,
    mul_comm _ (ENNReal.ofReal _), ← mul_assoc, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul]

end BoltzmannBlowup
