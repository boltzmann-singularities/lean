module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Gaussian normalisation in three dimensions

The reference Maxwellian in the incompressible scaling (`eq:BE`)
has unit mass. The Gaussian integral below gives its normalising
constant for the velocity moments in §2 (`sec:regular`).
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Real

namespace BoltzmannBlowup

/-- Total mass of the unnormalised Gaussian with unit covariance. -/
theorem spatial_half_gaussian_integral :
    (∫ ξ : Vel, Real.exp (-(‖ξ‖ ^ 2) / 2)) = (2 * π) ^ (3 / 2 : ℝ) := by
  have he (ξ : Vel) : -(‖ξ‖ ^ 2) / 2 = -(1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by ring
  simp_rw [he]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1/2),
    show Module.finrank ℝ Vel = 3 by simp [Vel], show π / (1 / 2) = 2 * π by ring]
  norm_num

end BoltzmannBlowup
