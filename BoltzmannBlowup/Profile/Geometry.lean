module

public import BoltzmannBlowup.Profile.Polar
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Moving samples and the Gaussian majorant

For `eq:profile` (2.9) retain the factor `relativeMultiplier`, uniformly
bounded by two and converging to one. For z ≥ 2, the transported
Gaussian is bounded by exp(−z²) as soon as log(1/τ) ≥ 6 and ‖x‖ ≤ 1.
Thus `profile_gaussian_bound` suffices for a single application of
dominated convergence on the entire positive z-axis.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannBlowup

/-- Admissible choices of time and velocity, varying arbitrarily with
the scale. No measurability in τ is required. -/
def AdmissibleSamples (t : ℝ → ℝ) (v : ℝ → Vel) : Prop :=
  ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v τ‖ ≤ 1

/-- An admissible time is eventually strictly between zero and one. -/
theorem AdmissibleSamples.time {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), t τ ∈ Ioo (0 : ℝ) 1 := by
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hsmall, hs, eventually_mem_nhdsWithin] with τ h hτ hp
  change 0 < τ at hp
  exact ⟨by linarith only [h, hτ.1.1], by linarith only [hp, hτ.1.2]⟩

/-- A positive power of the scale tends to zero. -/
theorem profile_power_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun τ : ℝ => τ ^ b) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun τ : ℝ => τ ^ b) := Real.continuous_rpow_const hb.le
  simpa only [Real.zero_rpow hb.ne'] using
    (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto

/-- The position of every sample is controlled by the stencil width
and the length of the time interval. -/
theorem parallelPoint_bound {b τ t : ℝ} {j m : ℕ} {v : Vel}
    (hτ : 0 < τ) (ht : t ∈ Icc (1 - τ) (1 - τ / 2)) (hv : ‖v‖ ≤ 1) (hj : j ≤ m) :
    ‖parallelPoint b j τ t v‖ ≤ (m : ℝ) * τ ^ b + τ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hτ.le _))]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Real.rpow_nonneg hτ.le _)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.1) hv).trans
      (by linarith only [ht.2, hτ])

/-- Positions on moving samples tend to zero for each fixed j. -/
theorem AdmissibleSamples.point {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v)
    {b : ℝ} (hb : 0 < b) (j : ℕ) :
    Tendsto (fun τ => parallelPoint b j τ (t τ) (v τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm := ((profile_power_zero hb).const_mul (j : ℝ)).add hi
  rw [mul_zero, add_zero] at hm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm)
  filter_upwards [hs, eventually_mem_nhdsWithin] with τ hτ hp
  exact parallelPoint_bound hp hτ.1 hτ.2 le_rfl

/-- The displacement of the high-speed ray tends to zero when z < 1. -/
theorem AdmissibleSamples.displacement {t : ℝ → ℝ} {v : ℝ → Vel}
    (hs : AdmissibleSamples t v) {z : ℝ} (hz : z < 1) :
    Tendsto (fun τ => (1 - t τ) * τ ^ (-z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (profile_power_zero (sub_pos.mpr hz))
  · filter_upwards [hs.time, eventually_mem_nhdsWithin] with τ ht hp
    change 0 < τ at hp
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (Real.rpow_nonneg hp.le _)
  · filter_upwards [hs, eventually_mem_nhdsWithin] with τ hτ hp
    change 0 < τ at hp
    rw [sub_eq_add_neg 1 z, Real.rpow_add hp, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [hτ.1.1]) (Real.rpow_nonneg hp.le _)

/-- Exact size of the rescaled partner velocity. -/
theorem radialVelocity_norm (z : ℝ) (ω : Ray) {τ : ℝ} (hτ : 0 < τ) :
    ‖radialVelocity z ω.val τ‖ = τ ^ (-z) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  rw [radialVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hτ _),
    hω, mul_one]

/-- The relative speed multiplier cannot exceed two on the exterior. -/
theorem relative_multiplier_bound (k : Kernel) {τ z : ℝ} {v : Vel}
    (hτ : 0 < τ) (hτ' : τ < 1) (hz : 0 < z) (hv : ‖v‖ ≤ 1) (ω : Ray) :
    ‖relativeMultiplier k v τ z ω‖ ≤ 2 := by
  have hr := Real.rpow_pos_of_pos hτ (-z)
  have hr' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ'.le (neg_nonpos.mpr hz.le)
  unfold relativeMultiplier
  have hp := div_nonneg (norm_nonneg (v - radialVelocity z ω.val τ)) hr.le
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp _)]
  refine (Real.rpow_le_rpow hp (show ‖v - radialVelocity z ω.val τ‖ / τ ^ (-z) ≤ 2
    from (div_le_iff₀ hr).mpr ?_) k.nonneg).trans
    (Real.rpow_le_self_of_one_le (by norm_num) k.le_one)
  linarith only [norm_sub_le v (radialVelocity z ω.val τ), radialVelocity_norm z ω hτ, hr', hv]

/-- The relative speed correction tends to one even for a moving
bounded observer. -/
theorem relative_multiplier_limit (k : Kernel) {v : ℝ → Vel}
    (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1) {z : ℝ} (hz : 0 < z) (ω : Ray) :
    Tendsto (fun τ => relativeMultiplier k (v τ) τ z ω) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hr := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz)
  have hs : Tendsto (fun τ => (τ ^ (-z))⁻¹ • v τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr.inv_tendsto_atTop)
    filter_upwards [hv, eventually_mem_nhdsWithin] with τ h hτ
    change 0 < τ at hτ
    have hp := (inv_pos.mpr (Real.rpow_pos_of_pos hτ (-z))).le
    rw [norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp h
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have ht := (hs.sub_const ω.val).norm.rpow_const (p := k.γ) (.inr k.nonneg)
  rw [zero_sub, norm_neg, hω, Real.one_rpow] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  change 0 < τ at hτ
  have hp := Real.rpow_pos_of_pos hτ (-z)
  have he : (τ ^ (-z))⁻¹ • v τ - ω.val =
      (τ ^ (-z))⁻¹ • (v τ - radialVelocity z ω.val τ) := by
    rw [radialVelocity, smul_sub, inv_smul_smul₀ hp.ne']
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), relativeMultiplier,
    div_eq_inv_mul]

/-- At large rescaled radii the transport Gaussian gives a fixed
integrable majorant on the whole ray. -/
theorem profile_gaussian_bound {τ t z : ℝ} {x : Vel} (hτ : 0 < τ)
    (hL : 6 ≤ Real.log (τ⁻¹)) (ht : t ≤ 1 - τ / 2) (hx : ‖x‖ ≤ 1)
    (hz : 0 < z) (ω : Ray) :
    Real.exp (-‖x + (1 - t) • radialVelocity z ω.val τ‖ ^ 2) ≤
      Real.exp 4 * Real.exp (-(z ^ 2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  by_cases hz' : z < 2
  · linarith only [sq_nonneg ‖x + (1 - t) • radialVelocity z ω.val τ‖,
      pow_le_pow_left₀ hz.le hz'.le 2]
  have hpow : τ * τ ^ (-z) = Real.exp ((z - 1) * Real.log (τ⁻¹)) := by
    rw [show τ * τ ^ (-z) = τ ^ (1 + -z) by rw [Real.rpow_add hτ, Real.rpow_one],
      Real.rpow_def_of_pos hτ, Real.log_inv]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hL (by linarith only [hz'] : 0 ≤ z - 1)
  have hp := Real.add_one_le_exp ((z - 1) * Real.log (τ⁻¹))
  rw [← hpow] at hp
  have htr : 0 ≤ 1 - t := by linarith only [ht, hτ]
  have hy : ‖(1 - t) • radialVelocity z ω.val τ‖ =
      (1 - t) * τ ^ (-z) := by
    rw [norm_smul, Real.norm_of_nonneg htr, radialVelocity_norm z ω hτ]
  have hnorm := norm_add_le (x + (1 - t) • radialVelocity z ω.val τ) (-x)
  rw [add_comm x, add_neg_cancel_right, norm_neg,
    add_comm ((1 - t) • radialVelocity z ω.val τ)] at hnorm
  have hlarge : z ≤ ‖x + (1 - t) • radialVelocity z ω.val τ‖ := by
    linarith only [hτ, hz', hnorm, hx, hp, hmul, hy, mul_le_mul_of_nonneg_right ht
      (Real.rpow_nonneg hτ.le (-z))]
  linarith only [pow_le_pow_left₀ hz.le hlarge 2]

end BoltzmannBlowup
