module

public import BoltzmannBlowup.Profile.Geometry
public import BoltzmannBlowup.Profile.Attenuation
public import BoltzmannBlowup.Mild.Map

/-!
# Pointwise limit of the rescaled nonlinear solution

In (2.9), `eq:profile`, the attenuation limit is only needed below
the Gaussian cutoff. Elsewhere its upper bound by one suffices.
The nonlinear gain divided by d B(U) tends to zero by (2.8),
uniformly in the time and position of every moving sample.

Main declarations `NegligibleGain.ray_limit`, `normalised_ray_limit` and
`profile_ray_term_limit`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

/-- Uniform estimate (2.8), `eq:remainder`, on the whole half-line. -/
def NegligibleGain (k : Kernel) (f : Gas) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ t ∈ Ici (0 : ℝ), ∀ x v : Vel,
    R ≤ bracket v → |integratedGain k f t x v| ≤ ε * envelope k t x v

/-- The nonlinear gain is negligible after normalisation by the
undamped initial velocity tail on every high-speed ray. -/
theorem NegligibleGain.ray_limit {k : Kernel} {f : Gas} (hg : NegligibleGain k f)
    {d z : ℝ} (hd : 0 < d) (hz : 0 < z)
    {t : ℝ → ℝ} (ht : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ t τ)
    (X : ℝ → Vel) (ω : Ray) :
    Tendsto (fun τ => integratedGain k f (t τ) (X τ) (radialVelocity z ω.val τ) /
      (d * profile k (radialVelocity z ω.val τ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hr := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz)
  have he : 0 < ε / 2 * d := by positivity
  filter_upwards [ht, hr.eventually (hg _ he), eventually_mem_nhdsWithin] with τ hτ h hτ'
  let w := radialVelocity z ω.val τ
  have hw : τ ^ (-z) ≤ bracket w := by
    rw [← radialVelocity_norm z ω hτ']
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hp := mul_pos hd (profile_pos k w)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  refine (h (t τ) hτ (X τ) w hw).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (envelope_le_profile k (t τ) (X τ) w) he.le).trans_lt ?_
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_right (half_lt_self hε) hp

private theorem attenuated_free_limit {k : Kernel} {f : Gas} {d b z : ℝ}
    (hf : GasBall k (2 * d) f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    (hz : 0 < z) (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) (ω : Ray) :
    Tendsto (fun τ =>
      attenuation k f 0 (t τ) (parallelPoint b j τ (t τ) (v τ)) (radialVelocity z ω.val τ) *
      (free k d (t τ) (parallelPoint b j τ (t τ) (v τ)) (radialVelocity z ω.val τ) /
        (d * profile k (radialVelocity z ω.val τ)))) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < radialCut k b j then rayAttenuation k f ω else 0)) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have hfree := free_ratio_cutoff k hd hb hu j hz hcross hcut hω hs
  by_cases h : z < radialCut k b j
  · rw [ite_eq_left h] at hfree ⊢
    have hr := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz)
    have ht := hs.time.mono fun _ ht => show _ ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩
    have ha := ray_attenuation_limit hf hc hf.radius_nonneg ht hr
      (hs.displacement (h.trans (radial_cut_bounds k hb hu j).2)) (hs.point hb j) ω
    simpa only [mul_one, radialVelocity] using ha.mul hfree
  · rw [ite_eq_right h] at hfree ⊢
    have hp (τ : ℝ) : 0 < free k d (t τ) (parallelPoint b j τ (t τ) (v τ))
        (radialVelocity z ω.val τ) / (d * profile k (radialVelocity z ω.val τ)) :=
      div_pos (datum_pos hd k _ _) (mul_pos hd (profile_pos k _))
    refine squeeze_zero' (Eventually.of_forall fun τ =>
      mul_nonneg (attenuation_pos _ _ _ _ _ _).le (hp τ).le) ?_ hfree
    exact Eventually.of_forall fun τ =>
      mul_le_of_le_one_left (hp τ).le (hf.attenuation_le_global le_rfl _ _)

/-- The pointwise nonlinear cutoff, for fixed positive z off the two
thresholds. This also covers z = 1 whenever it is admissible. -/
theorem normalised_ray_limit {k : Kernel} {f : Gas} {d b z : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hg : NegligibleGain k f) (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    (hz : 0 < z) (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) (ω : Ray) :
    Tendsto (fun τ => normalisedRay k f d b j t v τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < radialCut k b j then rayAttenuation k f ω else 0)) := by
  have ht : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ t τ :=
    hs.time.mono fun _ h => h.1.le
  have hl := (attenuated_free_limit hf.1 hd hc hb hu j hz hcross hcut hs ω).add
    (hg.ray_limit hd hz ht (fun τ => parallelPoint b j τ (t τ) (v τ)) ω)
  rw [add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [ht] with τ hτ
  rw [normalisedRay, hf.eq_global hτ, add_div, mul_div_assoc]

/-- The entire integrand converges, including the exact relative speed
and the radial logarithm. -/
theorem profile_ray_term_limit {k : Kernel} {f : Gas} {d b z : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hg : NegligibleGain k f) (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    (hz : 0 < z) (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) (ω : Ray) :
    Tendsto (fun τ => profileRayTerm k f d b j t v τ z ω) (𝓝[>] (0 : ℝ))
      (𝓝 (rayAttenuation k f ω * (Ioo (0 : ℝ) (radialCut k b j)).indicator
        (fun a : ℝ => a ^ (-9 / 10 : ℝ)) z)) := by
  have hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1 :=
    (show ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1
      from hs).mono fun _ h => h.2
  have hl := ((normalised_ray_limit hf hd hc hg hb hu j hz hcross hcut hs ω).mul
    (relative_multiplier_limit k hv hz ω)).mul (rescaled_weight_limit k hz)
  by_cases h : z < radialCut k b j
  · rw [indicator_of_mem (show z ∈ Ioo 0 (radialCut k b j) from ⟨hz, h⟩)]
    rw [ite_eq_left h, mul_one] at hl
    exact hl
  · rw [indicator_of_notMem (show z ∉ Ioo 0 (radialCut k b j) from fun hz' => h hz'.2),
      mul_zero]
    rw [ite_eq_right h, zero_mul, zero_mul] at hl
    exact hl

end BoltzmannBlowup
