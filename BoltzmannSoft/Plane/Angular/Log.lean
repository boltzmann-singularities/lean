module

public import BoltzmannSoft.Plane.Angular.LogRadial
public import BoltzmannSoft.Angular.Gaussian

/-!
# The Gaussian cutoff in the borderline integral

Remark 4 on dimension two. Section 2.2, `eq:log` (2.6). In `log_gaussian_bound`
the profile and the speed factor contribute a logarithmic tail at infinity. Split
at radius 2 and the Gaussian scale 1/τ. Dilation cancels the critical power in the
exterior, and the middle annulus is evaluated exactly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Metric

namespace BoltzmannSoft.Plane

namespace AngularLog

/-- The innermost region, with the velocity singularity retained. -/
def innerMass (k : Kernel) (R : ℝ) : Vel → ℝ :=
  (ball (0 : Vel) R).indicator (fun u => ‖u‖ ^ k.γ)

/-- Local integrability of the singular part, extended by zero. -/
theorem innerMass_integrable (k : Kernel) (R : ℝ) : Integrable (innerMass k R) :=
  (speed_integrableOn_ball k R).integrable_indicator measurableSet_ball

/-- The singular part is everywhere nonnegative. -/
theorem innerMass_nonneg (k : Kernel) (R : ℝ) (u : Vel) : 0 ≤ innerMass k R u :=
  indicator_nonneg (fun v _ => Real.rpow_nonneg (norm_nonneg v) _) u

end AngularLog

open AngularLog

/-- The radial logarithmic majorant in (2.6). This estimate includes the
whole velocity space and is uniform for 0 < τ ≤ 1. -/
theorem log_gaussian_bound (k : Kernel) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      Integrable (fun u : Vel => ‖u‖ ^ k.γ * profile k u * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) ∧
      (∫ u : Vel, ‖u‖ ^ k.γ * profile k u * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) ≤
        C * (1 + (log τ⁻¹) ^ (1 - 9 / 10 : ℝ)) := by
  refine Critical.gaussian_bound
    (W := fun u : Vel => ‖u‖ ^ k.γ * profile k u)
    ((speed_measurable k).mul (profile_contDiff k).continuous.measurable)
    (fun u => mul_nonneg (speed_nonneg _ _) (profile_pos k u).le)
    (innerMass_nonneg k 2) (innerMass_integrable k 2) ?_
    (fun _ _ h => profile_annulus k h) (fun _ h => profile_exterior k h) hc
  intro u h
  rw [innerMass, indicator_of_mem (mem_ball_zero_iff.mpr h)]
  exact mul_le_of_le_one_right (speed_nonneg k u) (profile_le_one _ _)

end BoltzmannSoft.Plane
