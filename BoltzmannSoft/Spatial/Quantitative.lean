module

public import BoltzmannSoft.Spatial.Application
public import BoltzmannSoft.Profile.Solution
public import BoltzmannSoft.Angular.Gain

/-!
# Sign and size of the spatial difference

Section 2.6. Before `eq:diff` (2.11), the leading coefficient of the time
derivative of the stencil has sign (−1)^(m+1). The explicit gap gives
an endpoint lower bound with the precise amplitude dependence d².
Only the scale at which the estimates hold depends on the amplitude
and on the angular density.

Main declarations `stencilCoefficient`, `IsMildFixedPoint.stencil_sign_of_continuity` and
`IsMildFixedPoint.quantitative_difference_of_controls`.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannSoft

/-- The signed difference of the two cutoff powers in (2.10). -/
theorem axis_coefficient_difference (k : Kernel) (b : ℝ) :
    spatialDifference k (axisCoefficient k b) =
      (-1 : ℝ) ^ differenceOrder k * (axisCoefficient k b 0 - axisCoefficient k b 1) := by
  rcases spatial_difference_cases k with ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩ <;>
    rw [hm, hΔ] <;> norm_num [secondDiff, thirdDiff, axisCoefficient]
  ring

/-- The leading difference is nonzero and its magnitude is the radial gap. -/
theorem axis_coefficient_gap (k : Kernel) {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    |spatialDifference k (axisCoefficient k b)| = axisCoefficient k b 0 - axisCoefficient k b 1 ∧
      0 < axisCoefficient k b 0 - axisCoefficient k b 1 := by
  have hg : axisCoefficient k b 1 < axisCoefficient k b 0 := (profile_cutoff_gap k hb hu).2.2
  refine ⟨?_, sub_pos.mpr hg⟩
  rw [axis_coefficient_difference, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (sub_pos.mpr hg)]

/-- A valid implicit constant in (2.11) independent of d and of the
angular kernel. -/
def stencilCoefficient (k : Kernel) (b : ℝ) : ℝ :=
  barrierFactor / 32 * profileCoefficient 1 *
    (axisCoefficient k b 0 - axisCoefficient k b 1) / 8

/-- Strict positivity of the coefficient for each allowed mesh. -/
theorem stencil_coefficient_pos (k : Kernel) {b : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    0 < stencilCoefficient k b :=
  div_pos (mul_pos (mul_pos (div_pos barrier_factor_pos (by norm_num))
    (profile_coefficient_pos zero_lt_one)) (axis_coefficient_gap k hb hu).2) (by norm_num)

variable {k : Kernel} {f : Gas} {d b : ℝ}

/-- The nonlinear gain is negligible in units of the logarithmic scale. -/
theorem IsMildFixedPoint.negligibleLocalGain (hf : IsMildFixedPoint k d f) :
    NegligibleLocalGain k f :=
  fun _ hη => gain_small hf.1 hη

/-- Relative approximation of every material derivative on the moving slab. -/
theorem IsMildFixedPoint.uniform_slope_of_continuity (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hc : ContinuousAtFocus f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |movingSlope k f b τ v j t + f 1 0 v * profileScale (profileCoefficient d) τ *
          axisCoefficient k b j| ≤ η * (f 1 0 v * profileScale (profileCoefficient d) τ) := by
  let δ := min (η / 7) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hscale : 7 * δ ≤ η := by linarith only [show δ ≤ η / 7 from min_le_left _ _]
  have hL := profileScale_atTop (profile_coefficient_pos hd)
  have hF := mul_pos (div_pos barrier_factor_pos (by norm_num : (0 : ℝ) < 32)) hd
  filter_upwards [sample_control_eventually hd hc (hf.uniform_frequency_profile hd hs)
    hf.negligibleLocalGain hb hu hF (fun _ hv => hf.terminal_unit_lower hd hs hv) hδ,
    hL.eventually (eventually_gt_atTop 0)] with τ h hL'
  intro j hj t ht v hv
  have hp := hf.pos hd (by norm_num : (1 : ℝ) ∈ Icc 0 2) 0 v
  exact (sample_derivative_error hp.le hL'.le (axis_coefficient_bound k hb hu j)
    hδ.le (min_le_right _ _) (h j hj t ht v hv)).trans
      (mul_le_mul_of_nonneg_right hscale (mul_pos hp hL').le)

/-- The difference of the characteristic slopes is positive for odd m and
negative for even m, uniformly in the observing velocity. -/
theorem IsMildFixedPoint.stencil_sign_of_continuity (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hc : ContinuousAtFocus f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
      0 < (-1 : ℝ) ^ (differenceOrder k + 1) *
        spatialDifference k (fun j => movingSlope k f b τ v j t) := by
  let A := axisCoefficient k b 0
  let B := axisCoefficient k b 1
  let η := (A - B) / 16
  have hgap : 0 < A - B := (axis_coefficient_gap k hb hu).2
  have hη : 0 < η := div_pos hgap (by norm_num)
  have hL := profileScale_atTop (profile_coefficient_pos hd)
  filter_upwards [hf.uniform_slope_of_continuity hd hs hc hb hu hη,
    hL.eventually (eventually_gt_atTop 0)] with τ he hL'
  intro t ht v hv
  let P := f 1 0 v * profileScale (profileCoefficient d) τ
  let g := fun j => movingSlope k f b τ v j t
  have hp : 0 < P := mul_pos (hf.pos hd (by norm_num) _ _) hL'
  have hpos := mul_pos hp hgap
  have hcen : |g 0 + P * A| ≤ η * P := he 0 (Nat.zero_le _) t ht v hv
  have hoff (j : ℕ) (hj : 0 < j) (hu : j ≤ differenceOrder k) : |g j + P * B| ≤ η * P := by
    have h := he j hu t ht v hv
    rw [axisCoefficient, ite_eq_right hj.ne'] at h
    exact h
  change 0 < (-1 : ℝ) ^ (differenceOrder k + 1) * spatialDifference k g
  rcases spatial_difference_cases k with ⟨hm, hΔ⟩ | ⟨hm, hΔ⟩
  · rw [hm] at hoff
    norm_num [hm, hΔ]
    linarith only [second_gap hcen hoff, show 0 < P * A - P * B - 4 * (η * P) by
      unfold η; linarith only [hpos]]
  · rw [hm] at hoff
    norm_num [hm, hΔ]
    exact lt_of_lt_of_le (by unfold η; linarith only [hpos]) (third_gap hcen hoff)

/-- The explicit endpoint estimate prior to substituting the pointwise
equation and continuity of the fixed point. -/
theorem IsMildFixedPoint.quantitative_difference_of_controls (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (hc : ContinuousAtFocus f) (he : CharacteristicEquation k f)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
      stencilCoefficient k b * d ^ 2 * τ * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ) ≤
        max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
          |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  have hF := mul_pos (div_pos barrier_factor_pos (by norm_num : (0 : ℝ) < 32)) hd
  filter_upwards [logarithmic_stencil_bound hd hc he (hf.uniform_frequency_profile hd hs)
    hf.negligibleLocalGain hb hu hF (fun _ hv => hf.terminal_unit_lower hd hs hv)] with τ h
  intro v hv
  refine le_trans (le_of_eq ?_) (h v hv)
  unfold stencilCoefficient profileScale profileCoefficient
  ring

end BoltzmannSoft
