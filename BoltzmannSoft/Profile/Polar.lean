module

public import BoltzmannSoft.Profile.Radial
public import BoltzmannSoft.Profile.Scale
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic polar coordinates for the full frequency

Section 2.5. For `eq:profile` (2.10), `frequency_polar` changes variables on ‖w‖ > 2.
We retain the relative speed in the angular integral. This avoids the
need to estimate the absolute error in replacing it by the radial speed.
The sphere carries ordinary surface area, with no probability factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannSoft

/-- Spherical coordinates and the logarithmic rescaling on the whole
exterior, including the part z > 2. -/
theorem exterior_velocity_integral {F : Vel → ℝ} (hF : Integrable F)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    (∫ w in {w : Vel | 1 < ‖w‖}, F w) =
      ∫ z in Ioi (0 : ℝ), Real.log (τ⁻¹) * (τ ^ (-z) * ((τ ^ (-z)) ^ 2 *
        ∫ ω : Ray, F (radialVelocity z ω.val τ) ∂(volume : Measure Vel).toSphere)) :=
  RadialScale.exterior_velocity_integral
    (show Module.finrank ℝ Vel - 1 = 2 by simp [Vel]) hF hτ hτ'

/-- Relative speed divided by the power of the incoming radius.
The indicator removes the inner ball where the speed factor may diverge. -/
def relativeMultiplier (k : Kernel) (v : Vel) (τ z : ℝ) (ω : Ray) : ℝ :=
  if 2 < τ ^ (-z) then (‖v - radialVelocity z ω.val τ‖ / τ ^ (-z)) ^ k.γ else 0

/-- The complete density in (2.10) with respect to dz dω. -/
def profileRayTerm (k : Kernel) (f : Gas) (d b : ℝ) (j : ℕ) (t : ℝ → ℝ)
    (v : ℝ → Vel) (τ z : ℝ) (ω : Ray) : ℝ :=
  normalisedRay k f d b j t v τ z ω * relativeMultiplier k (v τ) τ z ω *
    rescaledWeight k τ z

/-- Exact change of variables for the normalised exterior contribution
to the collision frequency. The upper tail is included. -/
theorem frequency_polar (k : Kernel) (f : Gas) {d τ : ℝ} (hd : 0 < d)
    (hτ : 0 < τ) (hτ' : τ < 1) (b : ℝ) (j : ℕ) (t : ℝ → ℝ) (v : ℝ → Vel)
    (hi : Integrable (fun w : Vel => ‖v τ - w‖ ^ k.γ *
      f (t τ) (parallelPoint b j τ (t τ) (v τ)) w)) :
    (∫ w in {w : Vel | 2 < ‖w‖},
      ‖v τ - w‖ ^ k.γ * f (t τ) (parallelPoint b j τ (t τ) (v τ)) w) / profileScale d τ =
      ∫ z in Ioi (0 : ℝ), ∫ ω : Ray, profileRayTerm k f d b j t v τ z ω
        ∂(volume : Measure Vel).toSphere :=
  RadialScale.frequency_polar (show Module.finrank ℝ Vel - 1 = 2 by simp [Vel])
    (p := degree k) (γ := k.γ) (by norm_num [degree]) hd hτ hτ'
    (f (t τ) (parallelPoint b j τ (t τ) (v τ))) (v τ) hi

end BoltzmannSoft
