module

public import BoltzmannSoft.Profile.Polar
public import BoltzmannSoft.Profile.MovingIntegrals
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Moving samples and the Gaussian majorant

Section 2.5. For `eq:profile` (2.10) retain the factor `relativeMultiplier`, uniformly
bounded by eight on ‖w‖ > 2 and converging to one. At large z the transport Gaussian
is bounded by exp(4−z²) once log(1/τ) ≥ 6 on the moving slab with ‖x‖ ≤ 1.
Thus `profile_gaussian_bound` suffices for a single application of
dominated convergence on the entire positive z-axis.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft

/-- Admissible choices of time and velocity, varying arbitrarily with
the scale. No measurability in τ is required. -/
def AdmissibleSamples (t : ℝ → ℝ) (v : ℝ → Vel) : Prop :=
  ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1

/-- An admissible time is eventually strictly between zero and one. -/
theorem AdmissibleSamples.time {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Ioo (0 : ℝ) 1 :=
  RadialScale.AdmissibleSamples.time hs

/-- A positive power of the scale tends to zero. -/
theorem profile_power_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun τ : ℝ => τ ^ b) (𝓝[>] 0) (𝓝 0) :=
  RadialScale.profile_power_zero hb

/-- The position of every sample is controlled by the stencil width
and the length of the time interval. -/
theorem parallelPoint_bound {b τ t : ℝ} {j m : ℕ} {v : Vel}
    (hτ : 0 < τ) (ht : t ∈ Icc (1 - τ) (1 - τ / 2)) (hv : ‖v‖ ≤ 1) (hj : j ≤ m) :
    ‖parallelPoint b j τ t v‖ ≤ (m : ℝ) * τ ^ b + τ :=
  RadialScale.parallelPoint_bound profile_axis_norm hτ ht hv hj

/-- Positions on moving samples tend to zero for each fixed j. -/
theorem AdmissibleSamples.point {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v)
    {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Tendsto (fun τ => parallelPoint b j τ (t τ) (v τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  RadialScale.AdmissibleSamples.point hs profile_axis_norm hb j

/-- Exact size of the rescaled partner velocity. -/
theorem radialVelocity_norm (z : ℝ) (ω : Ray) {τ : ℝ} (hτ : 0 < τ) :
    ‖radialVelocity z ω.val τ‖ = τ ^ (-z) :=
  RadialScale.velocity_norm z ω hτ

/-- On the exterior region, ‖v - w‖ ≥ ‖w‖/2 and γ > −3. -/
theorem relative_multiplier_bound (k : Kernel) {τ z : ℝ} {v : Vel}
    (hτ : 0 < τ) (hv : ‖v‖ ≤ 1) (ω : Ray) :
    ‖relativeMultiplier k v τ z ω‖ ≤ 8 :=
  RadialScale.relative_multiplier_bound k.gt_neg_three k.nonpos hτ hv ω

/-- The relative speed correction tends to one even for a moving
bounded observer. -/
theorem relative_multiplier_limit (k : Kernel) {v : ℝ → Vel}
    (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1) {z : ℝ} (hz : 0 < z) (ω : Ray) :
    Tendsto (fun τ => relativeMultiplier k (v τ) τ z ω) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  RadialScale.relative_multiplier_limit k.γ hv hz ω

/-- At large rescaled radii the transport Gaussian gives a fixed
integrable majorant on the whole ray. -/
theorem profile_gaussian_bound {τ t z : ℝ} {x : Vel} (hτ : 0 < τ)
    (hL : 6 ≤ Real.log (τ⁻¹)) (ht : t ≤ 1 - τ / 2) (hx : ‖x‖ ≤ 1)
    (hz : 0 < z) (ω : Ray) :
    Real.exp (-‖x + (1 - t) • radialVelocity z ω.val τ‖ ^ 2) ≤
      Real.exp 4 * Real.exp (-(z ^ 2)) :=
  RadialScale.gaussian_bound hτ hL ht hx hz ω

end BoltzmannSoft
