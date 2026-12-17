module

public import BoltzmannSoft.Spatial.Stencil
public import BoltzmannSoft.Profile.Frequency

/-!
# From the frequency profile to the spatial obstruction

Section 2.6. `log_difference_of_profile` establishes `eq:diff` (2.11) from
the frequency profile `eq:profile` (2.10), the gain estimate and
continuity. We retain the logarithmic factor needed in `eq:sob` (1.4).
The larger endpoint can depend on the observing velocity.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace BoltzmannSoft

private theorem sample_scale_error {ν L c δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (h : |ν / L - c| ≤ δ) : |ν - L * c| ≤ 2 * (δ * L) := by
  have he : ν - L * c = (ν / L - c) * L := by
    rw [sub_mul, div_mul_cancel₀ _ hL.ne', mul_comm c]
  rw [he, abs_mul, abs_of_pos hL]
  exact (mul_le_mul_of_nonneg_right h hL.le).trans (by linarith only [mul_pos hδ hL])

/-- Both powers of the normalised radial cutoffs lie in the unit interval. -/
theorem axis_coefficient_bound (k : Kernel) {b : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) (j : ℕ) : |axisCoefficient k b j| ≤ 1 := by
  have heq : axisCoefficient k b j = radialCut k b j ^ (1 - 9 / 10 : ℝ) := by
    unfold axisCoefficient radialCut
    split <;> rfl
  obtain ⟨hp, hs⟩ := radial_cut_bounds k hb hu j
  rw [heq, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_one hp.le hs.le (by norm_num)

/-- Simultaneous approximation of the value, loss and gain along the
parallel family of characteristics for every prescribed tolerance. -/
theorem sample_control_eventually {k : Kernel} {f : Gas} {d b F₀ δ : ℝ}
    (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hν : UniformFrequencyProfile k f d) (hg : NegligibleLocalGain k f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (hF₀ : 0 < F₀) (hmin : ∀ v : Vel, ‖v‖ ≤ 1 → F₀ ≤ f 1 0 v) (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        SampleControl (movingSamples f b τ v j t) (movingSlope k f b τ v j t)
          (f 1 0 v) (profileScale (profileCoefficient d) τ) (axisCoefficient k b j) δ := by
  have hC := profile_coefficient_pos hd
  have hL := profileScale_atTop hC
  have hfreq := hν.rescaled hb hu hδ
  have hgas := moving_samples_uniform hc hb (mul_pos hδ hF₀) (differenceOrder k)
  filter_upwards [hfreq, hgas, hL.eventually (eventually_gt_atTop 0),
    hg.samples hb (mul_pos hδ hF₀) hC] with τ hfreq' hgas' hL' hg'
  intro j hj t ht v hv
  have hF := hmin v hv
  refine ⟨loss k f t (parallelPoint b j τ t v) v,
    gain k f f t (parallelPoint b j τ t v) v, rfl, ?_, ?_, ?_⟩
  · refine (hgas' j hj t ht v hv).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hF hδ.le, mul_pos hδ hF₀]
  · exact sample_scale_error hL' hδ (hfreq' j hj t ht v hv)
  · refine (hg' j hj t ht v hv).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hL'.le) hδ.le

/-- Lower bound on the larger endpoint in terms of any positive minimum
F₀ of the terminal data on the closed unit ball. -/
theorem logarithmic_stencil_bound {k : Kernel} {f : Gas} {d b F₀ : ℝ}
    (hd : 0 < d) (hc : ContinuousAtFocus f)
    (he : CharacteristicEquation k f) (hν : UniformFrequencyProfile k f d)
    (hg : NegligibleLocalGain k f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (hF₀ : 0 < F₀) (hmin : ∀ v : Vel, ‖v‖ ≤ 1 → F₀ ≤ f 1 0 v) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
      τ * profileScale (F₀ * profileCoefficient d *
        (axisCoefficient k b 0 - axisCoefficient k b 1) / 8) τ ≤
        max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
          |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  let A := axisCoefficient k b 0
  let B := axisCoefficient k b 1
  let δ := (A - B) / 112
  let C := profileCoefficient d
  have hgap : B < A := (profile_cutoff_gap k hb hu).2.2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hL := profileScale_atTop (profile_coefficient_pos hd)
  have hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hs, sample_control_eventually hd hc hν hg hb hu hF₀ hmin hδ,
    hL.eventually (eventually_gt_atTop 0), eventually_mem_nhdsWithin]
      with τ hs' hsample hL' hτ
  change 0 < τ at hτ
  intro v hv
  have htime (s : ℝ) (ht : s ∈ Icc (1 - τ) (1 - τ / 2)) : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hs', ht.1], by linarith only [hτ, ht.2]⟩
  have hscale : profileScale (F₀ * profileCoefficient d *
      (axisCoefficient k b 0 - axisCoefficient k b 1) / 8) τ =
      F₀ * profileScale C τ * (A - B) / 8 := by
    unfold A B C profileScale
    ring
  rw [hscale]
  refine stencil_endpoint_bound k (u := movingSamples f b τ v) (g := movingSlope k f b τ v)
    hτ hgap (axis_coefficient_bound k hb hu 0) (axis_coefficient_bound k hb hu 1)
    hF₀ (hmin v hv) hL'.le (fun j _ s ht => he.moving b τ v j (htime s ht))
    (fun s ht => hsample 0 (Nat.zero_le _) s ⟨ht.1.le, ht.2.le⟩ v hv) ?_
  intro s ht j hj hj'
  have h := hsample j hj' s ⟨ht.1.le, ht.2.le⟩ v hv
  rw [axisCoefficient, ite_eq_right hj.ne'] at h
  exact h

/-- The full logarithmic lower estimate (2.11), uniformly over the
closed velocity ball. -/
theorem log_difference_of_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hd : 0 < d) (hc : ContinuousAtFocus f) (hp : ∀ v : Vel, 0 < f 1 0 v)
    (he : CharacteristicEquation k f) (hν : UniformFrequencyProfile k f d)
    (hg : NegligibleLocalGain k f) :
    LogDifference k f := by
  intro b hb hu
  obtain ⟨F₀, hF₀, hmin⟩ := terminal_lower hp hc
  exact ⟨_, div_pos (mul_pos (mul_pos hF₀ (profile_coefficient_pos hd))
      (sub_pos.mpr (show axisCoefficient k b 1 < axisCoefficient k b 0 from
        (profile_cutoff_gap k hb hu).2.2))) (by norm_num : (0 : ℝ) < 8),
    logarithmic_stencil_bound hd hc he hν hg hb hu hF₀ hmin⟩

end BoltzmannSoft
