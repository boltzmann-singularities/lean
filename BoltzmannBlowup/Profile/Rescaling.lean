module

public import BoltzmannBlowup.Profile.Window
public import BoltzmannBlowup.Profile.Samples
public import BoltzmannBlowup.Profile.Truncation

/-!
# The nonlinear frequency limit on the finite annulus

Section 2.7, `eq:profile` (2.9). On 0 < z < 2 the normalised radial
density is bounded by a constant times z^(−9/10). The angular and
radial limits give `nonlinear_rescaled_profile_limit`. The change of
variables in `window_rescaling` and the bounded truncation error then
give `moving_frequency_limit_via_window` directly along moving samples.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannBlowup

variable {k : Kernel} {d b : ℝ} {f : Gas} {t : ℝ → ℝ} {v : ℝ → Vel}

/-- The normalised radial integral on 0 < z < 2 converges to the
attenuation area times the integral of z^(−9/10) up to the cutoff. -/
theorem nonlinear_rescaled_profile_limit (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hc : ContinuousAtFocus f) (hg : NegligibleGain k f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ) (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => ∫ z in Ioo (0 : ℝ) 2, rescaledIntegrand k f d b j t v τ z)
      (𝓝[>] (0 : ℝ)) (𝓝 (attenuationArea k f *
        (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  refine rescaled_profile_limit k f hd hb hu j (rayAttenuation k f) ?_ ?_ ?_
  · refine Eventually.of_forall fun τ => ?_
    have hm : Measurable (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) := hf.1.1
    exact hm.comp (show Measurable (fun w : Vel =>
      (t τ, parallelPoint b j τ (t τ) (v τ), w)) by fun_prop)
  · refine Eventually.of_forall fun τ w => ?_
    exact (hf.1.abs_le _ _ w).trans
      (mul_le_mul_of_nonneg_left (envelope_le_profile k _ _ _) hf.1.radius_nonneg)
  · intro z hz _ hx hcut ω
    exact normalised_ray_limit hf hd hc hg hb hu j hz.1 hx hcut hs ω

/-- The two discarded radial tails and the relative speed replacement
have vanishing total error after division by d log(1/τ)^(1−q). -/
theorem window_error_limit (hf : GasBall k (2 * d) f) (hd : 0 < d)
    (hb : 0 < b) (j : ℕ) (hs : AdmissibleSamples t v) :
    Tendsto (fun τ =>
      loss k f (t τ) (parallelPoint b j τ (t τ) (v τ)) (v τ) / profileScale d τ -
        ∫ z in Ioo (0 : ℝ) 2, rescaledIntegrand k f d b j t v τ z)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let M := 2 * d * (16 * Real.pi + volume.real (Metric.ball (0 : Vel) 1) +
    9 * ∫ w : Vel, 1 / bracket w ^ 4)
  have hscale := profileScale_atTop hd
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hx := (hs.point hb j).norm
  rw [norm_zero] at hx
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hscale.const_div_atTop M))
  filter_upwards [hs, hs.time, hsmall, hx.eventually (gt_mem_nhds zero_lt_one),
    hscale.eventually (eventually_gt_atTop 0), eventually_mem_nhdsWithin]
    with τ h ht hu hX hp hτ
  change 0 < τ at hτ
  have hi : Integrable (fun w =>
      speed k w * f (t τ) (parallelPoint b j τ (t τ) (v τ)) w) := by
    simpa only [speed, zero_sub, norm_neg] using
      hf.loss_integrable ht.2.ne (parallelPoint b j τ (t τ) (v τ)) 0
  have he : |loss k f (t τ) (parallelPoint b j τ (t τ) (v τ)) (v τ) -
      (∫ w in radialWindow τ, speed k w * f (t τ) (parallelPoint b j τ (t τ) (v τ)) w)| ≤ M :=
    hf.truncated_frequency_error hτ hu.le h.1.2 hX.le h.2
  rw [window_rescaling k f hd hτ hu b j t v hi.integrableOn] at he
  have hsub (x y : ℝ) : x / profileScale d τ - y =
      (x - profileScale d τ * y) / profileScale d τ := by
    rw [sub_div, mul_div_cancel_left₀ _ hp.ne']
  rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right he hp.le

/-- The finite-annulus argument yields (2.9) for every admissible family
of times and velocities, with the same coefficient as the full radial integral. -/
theorem moving_frequency_limit_via_window (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hc : ContinuousAtFocus f) (hg : NegligibleGain k f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ) (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => loss k f (t τ) (parallelPoint b j τ (t τ) (v τ)) (v τ) /
      profileScale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (attenuationArea k f * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  have hl := (window_error_limit hf.1 hd hb j hs).add
    (nonlinear_rescaled_profile_limit hf hd hc hg hb hu j hs)
  rw [zero_add] at hl
  exact hl.congr (fun _ => sub_add_cancel _ _)

end BoltzmannBlowup
