module

public import BoltzmannBlowup.Profile.Attenuation
public import BoltzmannBlowup.Mild.Bounds

/-!
# Truncated attenuation estimates along the incoming ray

In §2.7 before (2.9), `eq:profile`, discard the velocities U > M in
the attenuation exponent, then use λ = (1−u)r. The theorems
`GasBall.attenuation_tail`, `attenuation_fibre_rescale`,
`ray_prefactor_limit` and `GasBall.ray_integrand_bound` give the estimates
on these two regions. They complement the proof by convergence of the
untruncated fibres in `Profile.Attenuation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology

namespace BoltzmannBlowup

variable {k : Kernel} {D : ℝ} {f : Gas}

/-- The large-partner tail in the attenuation exponent is O(D/M)
on all characteristics, uniformly up to time two. -/
theorem GasBall.attenuation_tail (hf : GasBall k D f) {M t : ℝ} (hM : 0 < M)
    (ht : t ≤ 2) (x v : Vel) :
    (∫ s in Icc (0 : ℝ) t, ∫ w in {w : Vel | M < bracket w},
      ‖v - w‖ ^ k.γ * f s (flight t s x v) w) ≤ D * (√π * (16 * π / M)) := by
  let μ := (volume.restrict {w : Vel | M < bracket w}).prod
    (volume.restrict (Icc (0 : ℝ) t))
  let G := fun z : Vel × ℝ => ‖v - z.1‖ ^ k.γ * f z.2 (flight t z.2 x v) z.1
  have hm : Measurable G :=
    Measurable.mul (show Measurable (fun z : Vel × ℝ => ‖v - z.1‖ ^ k.γ) by fun_prop)
      (hf.1.comp (show Measurable (fun z : Vel × ℝ => (z.2, flight t z.2 x v, z.1)) by
        unfold flight; fun_prop))
  have hsub : μ ≤ (volume.restrict {w : Vel | M ≤ bracket w}).prod
      (volume.restrict (Icc (0 : ℝ) 2)) := Measure.prod_mono
    (Measure.restrict_mono (fun w h => (show M < bracket w from h).le) le_rfl)
    (Measure.restrict_mono (Icc_subset_Icc le_rfl ht) le_rfl)
  obtain ⟨hi, _, htail⟩ := lineLoss_tail k t x v hM
  have hu := hi.const_mul D
  have hb (z) : G z ≤ D * lineLoss k t x v z := by
    unfold G lineLoss
    rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hf.le _ _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hiG : Integrable G μ := by
    refine (hu.mono_measure hsub).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h : 0 ≤ G z := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _ _ _)
    exact (Real.norm_of_nonneg h).le.trans (hb z)
  have h := (integral_mono hiG (hu.mono_measure hsub) hb).trans
    (integral_mono_measure hsub ?_ hu)
  · rw [integral_prod_symm _ hiG, integral_const_mul, integral_prod_symm _ hi] at h
    exact h.trans (mul_le_mul_of_nonneg_left htail hf.radius_nonneg)
  · exact ae_of_all _ fun z => mul_nonneg hf.radius_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (envelope_pos _ _ _ _).le)

/-- Change variable to λ = (1−u)r in the attenuation at fixed partner w. -/
theorem attenuation_fibre_rescale (k : Kernel) (f : Gas) {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (x ω w : Vel) :
    (∫ u in Icc (0 : ℝ) t, ‖r • ω - w‖ ^ k.γ * f u (flight t u x (r • ω)) w) =
    ∫ a in Icc ((1 - t) * r) r,
      (‖r • ω - w‖ ^ k.γ / r) * f (1 - a / r) (x + ((1 - t) * r) • ω - a • ω) w := by
  have hsub : Ioc ((1 - t) * r) r ⊆ Ioi (0 : ℝ) :=
    fun _ ha => (mul_nonneg (sub_nonneg.mpr ht.2) hr.le).trans_lt ha.1
  rw [reverse_time_integral _ ht.1 ht.2 hr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
  have he : flight t (1 - a / r) x (r • ω) = x + ((1 - t) * r) • ω - a • ω := by
    unfold flight
    rw [smul_smul, show (t - (1 - a / r)) * r = a - (1 - t) * r by field_simp; ring]
    module
  rw [he]
  ring

/-- The rescaled relative speed tends to the indicator of the hard-sphere kernel. -/
theorem ray_prefactor_limit (k : Kernel) (ω w : Vel) (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => ‖r • ω - w‖ ^ k.γ / r) atTop (𝓝 (if k.γ = 1 then 1 else 0)) := by
  have hr : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hw := hr.inv_tendsto_atTop.smul_const w
  have hv : Tendsto (fun r : ℝ => ‖ω - r⁻¹ • w‖) atTop (𝓝 1) := by
    simpa only [Pi.inv_apply, zero_smul, sub_zero, hω] using
      ((tendsto_const_nhds (x := ω)).sub hw).norm
  have hγ : Tendsto (fun r : ℝ => r ^ (k.γ - 1)) atTop
      (𝓝 (if k.γ = 1 then 1 else 0)) := by
    split
    · rename_i he
      simp [he]
    · rename_i hn
      rw [show k.γ - 1 = -(1 - k.γ) by ring]
      exact tendsto_rpow_neg_atTop (sub_pos.mpr (lt_of_le_of_ne k.le_one hn))
  have h := (hv.rpow_const (p := k.γ) (.inr k.nonneg)).mul hγ
  rw [Real.one_rpow, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have he : ω - r⁻¹ • w = r⁻¹ • (r • ω - w) := by
    rw [smul_sub, inv_smul_smul₀ hr.ne']
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,
    Real.div_rpow (norm_nonneg _) hr.le, Real.rpow_sub_one hr.ne']
  have hp := Real.rpow_pos_of_pos hr k.γ
  field_simp

private theorem scaled_gaussian {a r : ℝ} {y ω w : Vel} (hω : ‖ω‖ = 1)
    (hy : ‖y‖ ≤ 1) (hr : 0 < r) (hw : ‖w‖ ≤ r / 2) (ha : 0 ≤ a) :
    exp (-‖focusY (1 - a / r) (y - a • ω) w‖ ^ 2) ≤ exp 1 * exp (-(a ^ 2 / 8)) := by
  let Y := focusY (1 - a / r) (y - a • ω) w
  have hw' : ‖(a / r) • w‖ ≤ a / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha hr.le)]
    exact (mul_le_mul_of_nonneg_left hw (div_nonneg ha hr.le)).trans_eq (by field_simp)
  have he : a • ω = y + (a / r) • w - Y := by
    unfold Y focusY
    rw [sub_sub_cancel]
    module
  have hp : a ≤ 1 + a / 2 + ‖Y‖ := by
    calc
      a = ‖a • ω‖ := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ha]
      _ = ‖y + (a / r) • w - Y‖ := by rw [he]
      _ ≤ ‖y + (a / r) • w‖ + ‖Y‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add hy hw')) le_rfl
  rw [← Real.exp_add, Real.exp_le_exp]
  change -(‖Y‖ ^ 2) ≤ _
  have hb : a / 2 ≤ 1 + ‖Y‖ := by linarith only [hp]
  nlinarith only [pow_le_pow_left₀ (by positivity) hb 2, sq_nonneg (1 - ‖Y‖)]

/-- On U ≤ M and r > 2M, the rescaled integrand is bounded by a Gaussian
in λ, with constants independent even of M. -/
theorem GasBall.ray_integrand_bound (hf : GasBall k D f) {M r a : ℝ} (t : ℝ) (x ω w : Vel)
    (hω : ‖ω‖ = 1) (hy : ‖x + ((1 - t) * r) • ω‖ ≤ 1)
    (hw : bracket w ≤ M) (hr : 2 * M < r) (ha : 0 ≤ a) :
    |(‖r • ω - w‖ ^ k.γ / r) * f (1 - a / r) (x + ((1 - t) * r) • ω - a • ω) w| ≤
      (2 * D * exp 1) * exp (-(a ^ 2 / 8)) := by
  have h₁ : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hr' : 0 < r := by linarith only [h₁, hw, hr]
  have hw' : ‖w‖ ≤ r / 2 := by linarith only [hw, hr, h₂]
  have he : ‖r • ω‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr'.le, hω, mul_one]
  have hs : 1 ≤ ‖r • ω - w‖ := by
    linarith only [h₁, hw, hr, h₂, he, norm_sub_norm_le (r • ω) w]
  have hpre : ‖r • ω - w‖ ^ k.γ / r ≤ 2 := by
    apply (div_le_iff₀ hr').mpr
    exact (Real.rpow_le_self_of_one_le hs k.le_one).trans
      (by linarith only [he, norm_sub_le (r • ω) w, hw', hr'])
  have hD := hf.radius_nonneg
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hr'.le)
    (hf.nonneg _ _ _))]
  refine (mul_le_mul hpre (hf.le _ _ _) (hf.nonneg _ _ _) (by norm_num)).trans ?_
  unfold envelope
  have h := mul_le_mul (profile_le_one k w) (scaled_gaussian hω hy hr' hw' ha)
    (exp_pos _).le zero_le_one
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hD)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end BoltzmannBlowup
