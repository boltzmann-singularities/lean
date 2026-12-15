module

public import BoltzmannBlowup.Singularity.LowerBound
public import BoltzmannBlowup.Profile.Truncation
public import BoltzmannBlowup.Spatial.Solution

/-!
# Uniform constants on the moving slabs

In §§2.7–2.8, between `eq:profile` (2.9) and `eq:difference` (2.10),
the terminal density is bounded from below by a numerical multiple
of d. Theorem `IsMildFixedPoint.moving_sample_controls` gives this
bound, the quantitative estimate on the gain, uniform convergence
of the gas and the unnormalised frequency error on the same slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology

namespace BoltzmannBlowup

private theorem bracket_unit_le {v : Vel} (hv : ‖v‖ ≤ 1) : bracket v ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pow_le_pow_left₀ (norm_nonneg v) hv 2]⟩

/-- The profile has a common positive lower bound throughout the unit ball,
for every kernel from the constant kernel to hard spheres. -/
theorem profile_unit_lower (k : Kernel) {v : Vel} (hv : ‖v‖ ≤ 1) : 1 / 64 ≤ profile k v := by
  have hU := bracket_pos v
  have hL := profile_log_pos v
  have hB := bracket_unit_le hv
  have hp : 0 ≤ degree k := by unfold degree; linarith only [k.nonneg]
  have hp' : degree k ≤ 4 := by unfold degree; linarith only [k.le_one]
  have h₁ : bracket v ^ degree k ≤ 16 :=
    (Real.rpow_le_rpow hU.le hB hp).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp').trans (by norm_num))
  have hl : log (exp 1 + bracket v) ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (add_pos (exp_pos 1) hU), exp_one_lt_three, hB]
  have h₂ : log (exp 1 + bracket v) ^ (9 / 10 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow hL.le hl (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
  unfold profile
  apply one_div_le_one_div_of_le (by positivity)
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans_eq (by norm_num)

variable {k : Kernel} {f : Gas} {d : ℝ}

/-- The lower bound on f(1,0,v) for the entire observing velocity ball. -/
theorem IsMildFixedPoint.terminal_unit_lower (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) {v : Vel} (hv : ‖v‖ ≤ 1) :
    barrierFactor / 64 * d ≤ f 1 0 v := by
  have h := hf.lower_barrier hd hs (t := 1) (by norm_num) 0 v
  rw [free_at_one] at h
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (profile_unit_lower k hv) hd.le) barrier_factor_pos.le).trans h)

/-- Uniform gain bound on the observing ball, with the d² dependence explicit. -/
theorem IsMildFixedPoint.unit_gain_upper (hf : IsMildFixedPoint k d f)
    (t : ℝ) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1) :
    |gain k f f t x v| ≤ (96 * ∫ w : Vel, 1 / bracket w ^ 4) * d ^ 2 := by
  have hi : 0 ≤ ∫ w : Vel, 1 / bracket w ^ 4 := integral_nonneg fun _ => by positivity
  rw [abs_of_nonneg (hf.1.gain_nonneg _ _ _)]
  refine (hf.1.gain_bound t x v).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bracket_unit_le hv) (by norm_num : (0 : ℝ) ≤ 12)) hi)
    (mul_self_nonneg (2 * d))).trans_eq (by ring)

/-- The auxiliary bounds in (2.9) and (2.10) hold simultaneously on every
small enough moving slab. Their constants are independent of γ, b and d. -/
theorem IsMildFixedPoint.moving_sample_controls (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        barrierFactor / 64 * d ≤ f 1 0 v ∧
        |movingSamples f b τ v j t - f 1 0 v| ≤ ε * d ∧
        |gain k f f t (parallelPoint b j τ t v) v| ≤
          (96 * ∫ w : Vel, 1 / bracket w ^ 4) * d ^ 2 ∧
        |loss k f t (parallelPoint b j τ t v) v -
          (∫ w in {w : Vel | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ (τ ^ 2)⁻¹},
            ‖w‖ ^ k.γ * f t (parallelPoint b j τ t v) w)| ≤
          2 * d * (16 * π + volume.real (Metric.ball (0 : Vel) 1) +
            9 * ∫ w : Vel, 1 / bracket w ^ 4) := by
  have h := moving_samples_uniform (hf.continuousAtFocus hd hs) hb (mul_pos hε hd)
    (differenceOrder k)
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx := ((profile_power_zero hb).const_mul (differenceOrder k : ℝ)).add hi
  rw [mul_zero, add_zero] at hx
  filter_upwards [h, eventually_mem_nhdsWithin, hx.eventually (gt_mem_nhds zero_lt_one),
    hi.eventually (gt_mem_nhds zero_lt_one)] with τ hτ hp hX hu
  intro j hj t ht v hv
  exact ⟨hf.terminal_unit_lower hd hs hv, hτ j hj t ht v hv, hf.unit_gain_upper _ _ hv,
    hf.1.truncated_frequency_error hp hu.le ht.2
      ((parallelPoint_bound hp ht hv hj).trans hX.le) hv⟩

end BoltzmannBlowup
