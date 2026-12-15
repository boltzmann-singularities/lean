module

public import BoltzmannBlowup.Spatial.Stencil

/-!
# From the full frequency profile to the spatial obstruction

`log_difference_of_profile` establishes (2.10), `eq:difference`, using
the representative of (2.5). It retains the logarithmic gain required
for Remark 2, with no assumption that the large endpoint is common to
all velocities. `spatial_obstruction_of_profile` specialises the estimate
(2.9) to the stationary characteristics for Theorem 1.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace BoltzmannBlowup

private theorem sample_scale_error {ν L c δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (h : |ν / L - c| ≤ δ) : |ν - L * c| ≤ 2 * (δ * L) := by
  have he : ν - L * c = (ν / L - c) * L := by
    rw [sub_mul, div_mul_cancel₀ _ hL.ne', mul_comm c]
  rw [he, abs_mul, abs_of_pos hL]
  exact (mul_le_mul_of_nonneg_right h hL.le).trans (by linarith only [mul_pos hδ hL])

/-- Lower bound on the larger endpoint in terms of any positive minimum
F₀ of the terminal data on the closed unit ball. -/
theorem logarithmic_stencil_bound {k : Kernel} {f : Gas} {d b F₀ : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (he : CharacteristicEquation k f) (hν : UniformFrequencyProfile k f d)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    (hF₀ : 0 < F₀) (hmin : ∀ v : Vel, ‖v‖ ≤ 1 → F₀ ≤ f 1 0 v) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
      τ * profileScale (F₀ * profileCoefficient k f d *
        (axisCoefficient k b 0 - axisCoefficient k b 1) / 8) τ ≤
        max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
          |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  let A := axisCoefficient k b 0
  let B := axisCoefficient k b 1
  let δ := (A - B) / 448
  let C := profileCoefficient k f d
  have hgap : B < A := (profile_cutoff_gap k hb hu).2.2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hcoeff (j : ℕ) : |axisCoefficient k b j| ≤ 1 := by
    have heq : axisCoefficient k b j = radialCut k b j ^ (1 - 9 / 10 : ℝ) := by
      unfold axisCoefficient radialCut
      split <;> rfl
    obtain ⟨hp, hs⟩ := radial_cut_bounds k hb hu j
    rw [heq, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_one hp.le hs.le (by norm_num)
  have hC : 0 < C := profile_coefficient_pos hf.1 hd hc
  have hL := profileScale_atTop hC
  obtain ⟨M, hM⟩ := unit_gain_bound hf.1
  have hdom := hL.const_mul_atTop (mul_pos hδ hF₀)
  have hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hfreq := hν.rescaled (attenuation_area_pos hf.1 hc hf.1.radius_nonneg) hb hu hδ
  have hgas := moving_samples_uniform hc hb (mul_pos hδ hF₀) (differenceOrder k)
  filter_upwards [hs, hfreq, hgas, hL.eventually (eventually_gt_atTop 0),
    hdom.eventually (eventually_ge_atTop M), eventually_mem_nhdsWithin]
      with τ hs' hfreq' hgas' hL' hM' hτ
  change 0 < τ at hτ
  intro v hv
  have hF := hmin v hv
  have htime (s : ℝ) (ht : s ∈ Icc (1 - τ) (1 - τ / 2)) : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hs', ht.1], by linarith only [hτ, ht.2]⟩
  have hsample (s : ℝ) (ht : s ∈ Ioo (1 - τ) (1 - τ / 2)) (j : ℕ)
      (hj : j ≤ differenceOrder k) :
      SampleControl (movingSamples f b τ v j s) (movingSlope k f b τ v j s) (f 1 0 v)
        (profileScale C τ) (axisCoefficient k b j) δ := by
    have ht' : s ∈ Icc (1 - τ) (1 - τ / 2) := ⟨ht.1.le, ht.2.le⟩
    refine ⟨loss k f s (parallelPoint b j τ s v) v,
      gain k f f s (parallelPoint b j τ s v) v, rfl, ?_, ?_, ?_⟩
    · refine (hgas' j hj s ht' v hv).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hF hδ.le, mul_pos hδ hF₀]
    · exact sample_scale_error hL' hδ (hfreq' j hj s ht' v hv)
    · refine (hM s _ v hv).trans (hM'.trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hL'.le) hδ.le
  have hscale : profileScale (F₀ * profileCoefficient k f d *
      (axisCoefficient k b 0 - axisCoefficient k b 1) / 8) τ =
      F₀ * profileScale C τ * (A - B) / 8 := by
    unfold A B C profileScale
    ring
  rw [hscale]
  refine stencil_endpoint_bound k (u := movingSamples f b τ v) (g := movingSlope k f b τ v)
    hτ hgap (hcoeff 0) (hcoeff 1) hF₀ hF hL'.le
    (fun j _ s ht => he.moving b τ v j (htime s ht))
    (fun s ht => hsample s ht 0 (Nat.zero_le _)) ?_
  intro s ht j hj hj'
  have h := hsample s ht j hj'
  rw [axisCoefficient, ite_eq_right hj.ne'] at h
  exact h

/-- The full logarithmic lower estimate (2.10), uniformly over the
closed velocity ball. -/
theorem log_difference_of_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (he : CharacteristicEquation k f) (hν : UniformFrequencyProfile k f d) :
    LogDifference k f := by
  intro b hb hu
  obtain ⟨F₀, hF₀, hmin⟩ := terminal_lower hf hd hc
  exact ⟨_, div_pos (mul_pos (mul_pos hF₀ (profile_coefficient_pos hf.1 hd hc))
      (sub_pos.mpr (show axisCoefficient k b 1 < axisCoefficient k b 0 from
        (profile_cutoff_gap k hb hu).2.2))) (by norm_num : (0 : ℝ) < 8),
    logarithmic_stencil_bound hf hd hc he hν hb hu hF₀ hmin⟩

/-- The spatial derivative in Theorem 1 is unbounded in every
space-time neighbourhood of (1,0) on the velocity-zero slice. -/
theorem spatial_obstruction_of_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (he : CharacteristicEquation k f) (hν : UniformFrequencyProfile k f d)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiff ℝ ∞ (fun x => f t x 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r| := by
  refine spatial_unbounded_of_profile k f (d := d) (profile_coefficient_pos hf.1 hd hc)
    (hν.axis (attenuation_area_pos hf.1 hc hf.1.radius_nonneg)) he.axis
    (hf.pos hd (by norm_num) _ _) hc.axis hs ?_
  intro t _ x
  exact ⟨hf.1.1.comp (show Measurable (fun w : Vel => (t, x, w)) by fun_prop),
    hf.1.nonneg t x, fun w => (hf.1.le t x w).trans
      (mul_le_mul_of_nonneg_left (envelope_le_profile k t x w) hf.1.radius_nonneg)⟩

end BoltzmannBlowup
