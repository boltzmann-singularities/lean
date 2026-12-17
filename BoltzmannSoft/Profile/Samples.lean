module

public import BoltzmannSoft.Profile.Geometry
public import BoltzmannSoft.Mild.WeightedIteration
public import BoltzmannSoft.Collision.Operator

/-!
# Pointwise limit of the rescaled nonlinear solution

In §2.5, `eq:profile` (2.10), the error in `eq:approx` (2.5) divided by
d B(U) goes to zero on every high-speed ray. We pass to the limit directly
on the nonlinear integrand, using the Gaussian cutoff for the free datum.

Main declarations `ProfileControl.ray_limit`, `normalised_ray_limit` and
`profile_ray_term_limit`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft

/-- The barrier and approximation in (2.5). Only nonnegative times
at most one enter the approximation. -/
structure ProfileControl (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- The measurable gas is dominated by the transported Gaussian. -/
  ball : GasBall k (2 * d) f
  /-- The positive power gain in the approximation to free transport. -/
  approx : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x w : Vel,
    |f t x w - free k d t x w| ≤ C * bracket w ^ (-kappa k) * envelope k t x w

/-- The free evolution itself satisfies the hypotheses of `eq:profile`. -/
theorem free_profile_control (k : Kernel) {d : ℝ} (hd : 0 < d) :
    ProfileControl k d (free k d) := by
  have hm : BorelGas (free k d) :=
    (contDiff_omega_iff_analyticOnNhd.mpr (free_analytic k d)).continuous.measurable
  refine ⟨⟨hm, ?_⟩, 1, zero_lt_one, ?_⟩
  · intro t x w
    exact ⟨(datum_pos hd k _ _).le, (free_le_envelope k hd.le t x w).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hd]) (envelope_pos ..).le)⟩
  · intro t _ x w
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_one
      (Real.rpow_nonneg ((one_le_bracket w).trans' zero_le_one) _)) (envelope_pos ..).le

/-- Even on moving samples the normalised nonlinear correction vanishes
on every positive ray. -/
theorem ProfileControl.ray_limit {k : Kernel} {f : Gas} {d z : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d) (hz : 0 < z)
    {t : ℝ → ℝ} (ht : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Ioo (0 : ℝ) 1)
    (X : ℝ → Vel) (ω : Ray) :
    Tendsto (fun τ =>
      (f (t τ) (X τ) (radialVelocity z ω.val τ) -
        free k d (t τ) (X τ) (radialVelocity z ω.val τ)) /
      (d * profile k (radialVelocity z ω.val τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hf.approx
  refine RadialScale.correction_limit (p := degree k) (C := C)
    (F := fun τ => f (t τ) (X τ)) (G := fun τ => free k d (t τ) (X τ))
    (kappa_pos k) hd hz ?_ ω
  filter_upwards [ht] with τ hτ
  intro w
  exact (h (t τ) ⟨hτ.1.le, hτ.2.le⟩ (X τ) w).trans
    (mul_le_mul_of_nonneg_left (envelope_le_profile k (t τ) (X τ) w)
      (mul_nonneg hC.le (Real.rpow_nonneg (bracket_pos _).le _)))

/-- The pointwise nonlinear cutoff for fixed positive z off the two
thresholds. -/
theorem normalised_ray_limit {k : Kernel} {f : Gas} {d b z : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    (hz : 0 < z) (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) (ω : Ray) :
    Tendsto (fun τ => normalisedRay k f d b j t v τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < radialCut k b j then 1 else 0)) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have hl := (hf.ray_limit hd hz hs.time (fun τ => parallelPoint b j τ (t τ) (v τ)) ω).add
    (free_ratio_cutoff k hd hb hu j hz hcross hcut hω hs)
  rw [zero_add] at hl
  refine hl.congr (fun τ => ?_)
  rw [← add_div, sub_add_cancel]
  rfl

/-- The entire integrand converges, including the exact relative speed
and the radial logarithm. -/
theorem profile_ray_term_limit {k : Kernel} {f : Gas} {d b z : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    (hz : 0 < z) (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) (ω : Ray) :
    Tendsto (fun τ => profileRayTerm k f d b j t v τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 ((Ioo (0 : ℝ) (radialCut k b j)).indicator
        (fun a : ℝ => a ^ (-9 / 10 : ℝ)) z)) :=
  RadialScale.moving_ray_limit (γ := k.γ) (p := degree k) (d := d)
    (c := radialCut k b j) (v := v)
    (F := fun τ => f (t τ) (parallelPoint b j τ (t τ) (v τ)))
    (by filter_upwards [hs] with _ h; exact h.2) hz ω
    (normalised_ray_limit hf hd hb hu j hz hcross hcut hs ω)

end BoltzmannSoft
