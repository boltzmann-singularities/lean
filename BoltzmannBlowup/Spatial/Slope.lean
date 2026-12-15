module

public import BoltzmannBlowup.Spatial.Solution

/-!
# Constant sign of the difference of derivatives

Section 2.8, before (2.10), `eq:difference`. Theorem
`IsMildFixedPoint.uniform_slope` gives the expansion for the individual
characteristic derivatives on the whole moving slab. The coefficient
calculation `axis_coefficient_difference` and the error bounds yield
`IsMildFixedPoint.stencil_derivative_sign` with the parity made explicit.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup

/-- Exact signed difference of the cutoff powers in (2.9). -/
theorem axis_coefficient_difference (k : Kernel) (b : ℝ) :
    spatialDifference k (axisCoefficient k b) =
      (-1 : ℝ) ^ differenceOrder k * (axisCoefficient k b 0 - axisCoefficient k b 1) := by
  rcases spatial_difference_cases k with ⟨hm,hΔ⟩ | ⟨hm,hΔ⟩ | ⟨hm,hΔ⟩ <;>
    rw [hm, hΔ] <;> norm_num [thirdDiff, fourthDiff, fifthDiff, axisCoefficient]
  ring

/-- Taking absolute values gives the positive gap asserted in §2.8. -/
theorem axis_coefficient_gap (k : Kernel) {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    |spatialDifference k (axisCoefficient k b)| = axisCoefficient k b 0 - axisCoefficient k b 1 ∧
      0 < axisCoefficient k b 0 - axisCoefficient k b 1 := by
  have hg : axisCoefficient k b 1 < axisCoefficient k b 0 := (profile_cutoff_gap k hb hu).2.2
  refine ⟨?_, sub_pos.mpr hg⟩
  rw [axis_coefficient_difference, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (sub_pos.mpr hg)]

variable {k : Kernel} {f : Gas} {d b : ℝ}

/-- Uniform leading term of the material derivative. The tolerance η is
relative to the common positive scale f(1,0,v) times the frequency scale. -/
theorem IsMildFixedPoint.uniform_slope (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hb : 0 < b) (hu : b < 1 / spatialIndex k)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |movingSlope k f b τ v j t + f 1 0 v * profileScale (profileCoefficient k f d) τ *
          axisCoefficient k b j| ≤ η * (f 1 0 v * profileScale (profileCoefficient k f d) τ) := by
  let δ := min (η / 7) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hc := hf.continuousAtFocus hd hs
  have hC := profile_coefficient_pos hf.1 hd hc
  have hL := profileScale_atTop hC
  obtain ⟨F, hp, hF⟩ := terminal_lower hf hd hc
  obtain ⟨M, hM⟩ := unit_gain_bound hf.1
  have hg := hL.const_mul_atTop (mul_pos hδ hp)
  have hν := (hf.uniform_frequency_profile hd hs).rescaled
    (attenuation_area_pos hf.1 hc hf.1.radius_nonneg) hb hu hδ
  have hu' := moving_samples_uniform hc hb (mul_pos hδ hp) (differenceOrder k)
  filter_upwards [hu', hν, hg.eventually (eventually_ge_atTop M),
    hL.eventually (eventually_gt_atTop 0)] with τ hf' hν' hg' hL'
  intro j hj t ht v hv
  have hF' := hF v hv
  have hpos := hp.trans_le hF'
  have ha : |axisCoefficient k b j| ≤ 1 := by
    have he : axisCoefficient k b j = radialCut k b j ^ (1 - 9 / 10 : ℝ) := by
      unfold axisCoefficient radialCut
      split <;> rfl
    obtain ⟨h₁,h₂⟩ := radial_cut_bounds k hb hu j
    rw [he, abs_of_nonneg (Real.rpow_nonneg h₁.le _)]
    exact Real.rpow_le_one h₁.le h₂.le (by norm_num)
  have hscale : 7 * δ ≤ η := by linarith only [show δ ≤ η / 7 from min_le_left _ _]
  refine le_trans (sample_derivative_error (value := movingSamples f b τ v j t) hpos.le hL'.le
    ha hδ.le (min_le_right _ _) ?_) (mul_le_mul_of_nonneg_right hscale (mul_pos hpos hL').le)
  refine ⟨loss k f t (parallelPoint b j τ t v) v, gain k f f t (parallelPoint b j τ t v) v,
    rfl, ?_, ?_, ?_⟩
  · exact (hf' j hj t ht v hv).trans
      (by linarith only [mul_le_mul_of_nonneg_left hF' hδ.le, mul_pos hδ hp])
  · have h := mul_le_mul_of_nonneg_right (hν' j hj t ht v hv)
      (abs_nonneg (profileScale (profileCoefficient k f d) τ))
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hL'.ne', abs_of_pos hL'] at h
    rw [mul_comm _ (axisCoefficient k b j)]
    exact h.trans (by linarith only [mul_pos hδ hL'])
  · refine (hM t _ v hv).trans (hg'.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF' hL'.le) hδ.le

/-- On every sufficiently small slab the difference of the characteristic
derivatives is positive for odd m and negative for even m, uniformly in v. -/
theorem IsMildFixedPoint.stencil_derivative_sign (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
      0 < (-1 : ℝ) ^ (differenceOrder k + 1) *
        spatialDifference k (fun j => movingSlope k f b τ v j t) := by
  let A := axisCoefficient k b 0
  let B := axisCoefficient k b 1
  let η := (A - B) / 64
  have hgap : 0 < A - B := (axis_coefficient_gap k hb hu).2
  have hη : 0 < η := div_pos hgap (by norm_num)
  have hL := profileScale_atTop (profile_coefficient_pos hf.1 hd (hf.continuousAtFocus hd hs))
  filter_upwards [hf.uniform_slope hd hs hb hu hη,
    hL.eventually (eventually_gt_atTop 0)] with τ he hL'
  intro t ht v hv
  let P := f 1 0 v * profileScale (profileCoefficient k f d) τ
  let g := fun j => movingSlope k f b τ v j t
  have hp : 0 < P := mul_pos (hf.pos hd (by norm_num) _ _) hL'
  have hpos := mul_pos hp hgap
  have hcen : |g 0 + P * A| ≤ η * P := he 0 (Nat.zero_le _) t ht v hv
  have hoff (j : ℕ) (hj : 0 < j) (hu : j ≤ differenceOrder k) : |g j + P * B| ≤ η * P := by
    have h := he j hu t ht v hv
    rw [axisCoefficient, ite_eq_right hj.ne'] at h
    exact h
  change 0 < (-1 : ℝ) ^ (differenceOrder k + 1) * spatialDifference k g
  rcases spatial_difference_cases k with ⟨hm,hΔ⟩ | ⟨hm,hΔ⟩ | ⟨hm,hΔ⟩
  · rw [hm] at hoff
    norm_num [hm, hΔ]
    exact lt_of_lt_of_le (by unfold η; linarith only [hpos]) (third_gap hcen hoff)
  · rw [hm] at hoff
    norm_num [hm, hΔ]
    linarith only [fourth_gap hcen hoff, show 0 < P * A - P * B - 16 * (η * P) by
      unfold η; linarith only [hpos]]
  · rw [hm] at hoff
    norm_num [hm, hΔ]
    exact lt_of_lt_of_le (by unfold η; linarith only [hpos]) (fifth_gap hcen hoff)

end BoltzmannBlowup
