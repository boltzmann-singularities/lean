module

public import BoltzmannBlowup.Profile.Geometry
public import BoltzmannBlowup.Data.Analytic

/-!
# Asymptotics of the incoming width on logarithmic rays

The proof of §2.7 following (2.9), `eq:profile`, uses the asymptotic
equivalence in `radial_width_limit`. We prove this for fixed z with
its full logarithmic factor. `central_displacement` allows every z > 0
on the central line. `outer_ray_gaussian_limit` gives the zero limit of
W/B beyond z = 1 directly from the displacement.
-/

@[expose] public section
noncomputable section

open Filter Real Set Topology

namespace BoltzmannBlowup

/-- As |w| tends to infinity, replacing the bracket by |w| and the
shifted logarithm by log |w| preserves the leading term in D. -/
theorem width_asymptotic (k : Kernel) {ι : Type*} {l : Filter ι} {w : ι → Vel}
    (hr : Tendsto (fun i => ‖w i‖) l atTop) :
    Tendsto (fun i => width k (w i) /
      (‖w i‖ ^ widthExponent k * log ‖w i‖ ^ (1 / 24 : ℝ))) l (𝓝 1) := by
  have hU : Tendsto (fun i => bracket (w i) / ‖w i‖) l (𝓝 1) := by
    have hb := hr.inv_tendsto_atTop.const_add (1 : ℝ)
    rw [add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
      exact (one_le_div hi).mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    change bracket (w i) / ‖w i‖ ≤ 1 + ‖w i‖⁻¹
    rw [div_le_iff₀ hi, add_mul, one_mul, inv_mul_cancel₀ hi.ne']
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hi]⟩
  have hE : Tendsto (fun i => (exp 1 + bracket (w i)) / ‖w i‖) l (𝓝 1) := by
    simpa only [add_div, zero_add] using (hr.const_div_atTop (exp 1)).add hU
  have hL : Tendsto (fun i => log (exp 1 + bracket (w i)) / log ‖w i‖) l (𝓝 1) := by
    have h := ((hE.log one_ne_zero).div_atTop (tendsto_log_atTop.comp hr)).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 1)] with i hi
    have hU' := bracket_pos (w i)
    have hl := log_pos hi
    rw [Function.comp_apply, Real.log_div (by positivity) (zero_lt_one.trans hi).ne', sub_div, div_self hl.ne',
      sub_add_cancel]
  have h := (hU.rpow_const (p := widthExponent k) (.inl one_ne_zero)).mul
    (hL.rpow_const (p := 1 / 24) (.inl one_ne_zero))
  rw [Real.one_rpow, Real.one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 1)] with i hi
  rw [Real.div_rpow (bracket_pos _).le (norm_nonneg _),
    Real.div_rpow (profile_log_pos _).le (log_pos hi).le, div_mul_div_comm]
  rfl

/-- The exact width asymptotic D(U) ∼ τ^(−az)(Λz)^β used in (2.9). -/
theorem radial_width_limit (k : Kernel) {z : ℝ} (hz : 0 < z) (ω : Ray) :
    Tendsto (fun τ : ℝ => width k (radialVelocity z ω.val τ) /
      (τ ^ (-(widthExponent k * z)) * (log (τ⁻¹) * z) ^ (1 / 24 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hr : Tendsto (fun τ => ‖radialVelocity z ω.val τ‖) (𝓝[>] (0 : ℝ)) atTop := by
    refine (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hz)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    exact (radialVelocity_norm z ω hτ).symm
  refine (width_asymptotic k hr).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  change 0 < τ at hτ
  rw [radialVelocity_norm z ω hτ, ← Real.rpow_mul hτ.le, Real.log_rpow hτ, Real.log_inv,
    neg_mul, neg_mul, mul_comm z, mul_comm z, neg_mul]

/-- On the central line no exclusion of z = 1−b is needed for comparability. -/
theorem central_displacement {b z : ℝ} (hz : 0 < z) {ω : Vel} (hω : ‖ω‖ = 1) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2), ∀ v : Vel, ‖v‖ ≤ 1 →
      τ ^ (1 - z) / 8 ≤ ‖parallelPoint b 0 τ t v + (1 - t) • radialVelocity z ω τ‖ ∧
      ‖parallelPoint b 0 τ t v + (1 - t) • radialVelocity z ω τ‖ ≤ 2 * τ ^ (1 - z) := by
  simpa only [lineExponent, ite_true, Nat.cast_zero, zero_add, parallelPoint, zero_mul] using
    parallel_displacement (b := 1) hω hz (by linarith only [hz]) 0

/-- Beyond z = 1 even the broader envelope divided by B(U) tends to zero. -/
theorem outer_ray_gaussian_limit (k : Kernel) {b z : ℝ} (hb : 0 < b) (hz : 1 < z)
    (j : ℕ) (ω : Ray) {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => envelope k (t τ) (parallelPoint b j τ (t τ) (v τ))
      (radialVelocity z ω.val τ) / profile k (radialVelocity z ω.val τ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have he : lineExponent b z j = 1 - z := by
    simp only [lineExponent, min_eq_right (show 1 - z ≤ b by linarith), ite_self]
  have hl : Tendsto (fun τ => ‖parallelPoint b j τ (t τ) (v τ) +
      (1 - t τ) • radialVelocity z ω.val τ‖) (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hz)).atTop_div_const
        (by norm_num : (0 : ℝ) < 8))
    have hp := parallel_displacement (b := b) hω (zero_lt_one.trans hz) (by linarith) j
    rw [he] at hp
    filter_upwards [hp, hs] with τ h hτ
    exact (h _ hτ.1 _ hτ.2).1
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hl)).congr' ?_
  exact Eventually.of_forall fun τ => (mul_div_cancel_left₀ _ (profile_pos k _).ne').symm

end BoltzmannBlowup
