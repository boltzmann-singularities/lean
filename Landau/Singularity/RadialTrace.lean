module

public import Landau.Singularity.TraceSubstitution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotic trace of the incoming diffusion matrix

In the coordinates of `TraceSubstitution`, the radial density tends
to four below one and zero above one. A single integrable Cauchy
majorant suffices for both regions. This proves the asymptotic
`tendsto_radialTrace` of §4.3 and gives the exact factor `32π` when
the spherical measure and kernel trace are included.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

private def argument (b u : ℝ) : ℝ :=
  scaleTime (exp b) * logRay b u * D (logRadius b u)

private theorem argument_nonneg (b u : ℝ) : 0 ≤ argument b u :=
  mul_nonneg (mul_nonneg (scaleTime_pos (exp_pos _)).le (logRay_nonneg _ _))
    (D_pos (logRadius_pos _ _)).le

private theorem argument_upper {b u : ℝ} (hb : 0 ≤ b) (hu : u ^ 4 ≤ 1) :
    argument b u ≤ logRadius b u / exp b := by
  have hr : logRay b u ≤ logRadius b u := by
    simpa only [R_logRay hb] using le_R (logRay b u)
  have hd : D (logRadius b u) ≤ D (exp b) :=
    D_strictMonoOn.monotoneOn (logRadius_pos _ _).le (exp_pos _).le
      (exp_le_exp.mpr (mul_le_of_le_one_right hb hu))
  have hD := D_pos (exp_pos b)
  calc
    _ ≤ scaleTime (exp b) * logRadius b u * D (exp b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (scaleTime_pos (exp_pos _)).le) hd
        (D_pos (logRadius_pos _ _)).le (mul_pos (scaleTime_pos (exp_pos _))
          (logRadius_pos _ _)).le
    _ = _ := by rw [scaleTime]; field_simp

private theorem argument_lower {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) :
    logRadius b u / exp b / 2 ≤ argument b u := by
  have hb' := zero_le_one.trans hb
  have ha : exp b ≤ logRadius b u :=
    exp_le_exp.mpr (le_mul_of_one_le_right hb' (one_le_pow₀ hu))
  have hr : logRadius b u / 2 ≤ logRay b u := by
    have h : 2 ≤ logRadius b u := by linarith [add_one_le_exp b]
    nlinarith [logRay_sq hb' u, logRay_nonneg b u]
  have hd : D (exp b) ≤ D (logRadius b u) :=
    D_strictMonoOn.monotoneOn (exp_pos _).le (logRadius_pos _ _).le ha
  have hD := D_pos (exp_pos b)
  calc
    _ = scaleTime (exp b) * (logRadius b u / 2) * D (exp b) := by
      rw [scaleTime]
      field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hr (scaleTime_pos (exp_pos _)).le) hd
      hD.le (mul_nonneg (scaleTime_pos (exp_pos _)).le (logRay_nonneg _ _))

private theorem ratio_eq (b u : ℝ) :
    logRadius b u / exp b = exp (b * (u ^ 4 - 1)) := by
  rw [logRadius, ← exp_sub, mul_sub, mul_one]

private theorem ratio_lower {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) :
    u ≤ logRadius b u / exp b := by
  have hp : u ≤ u ^ 4 := by
    simpa using pow_le_pow_right₀ hu (by decide : 1 ≤ 4)
  rw [ratio_eq]
  exact le_trans (by nlinarith) (add_one_le_exp _)

private theorem traceDensity_nonneg {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    0 ≤ traceDensity b u := by
  have h₁ := log_nonneg (one_le_logRadius hb u)
  have h₂ := L_pos (logRadius_pos b u).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (rpow_nonneg (div_nonneg h₁ h₂.le) _)) (phi_pos _).le) (exp_pos _).le

private theorem traceDensity_upper {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    traceDensity b u ≤ 4 * phi (argument b u) := by
  have ha := logRadius_pos b u
  have h₁ := log_nonneg (one_le_logRadius hb u)
  have h₂ := L_pos ha.le
  have h₃ : log (logRadius b u) ≤ L (logRadius b u) :=
    log_le_log ha (le_add_of_nonneg_left (exp_pos 1).le)
  refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num)
    (rpow_nonneg (div_nonneg h₁ h₂.le) _)) (phi_pos _).le)
    (exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_R _)))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (rpow_le_one (div_nonneg h₁ h₂.le) ((div_le_one h₂).mpr h₃) (by norm_num)))
    (phi_pos _).le

/-- A uniform majorant after the fourth-root logarithmic substitution. -/
theorem traceDensity_bound {b u : ℝ} (hb : 1 ≤ b) (hu : 0 < u) :
    ‖traceDensity b u‖ ≤ 16 * (1 + u ^ 2)⁻¹ := by
  have hb' := zero_le_one.trans hb
  rw [Real.norm_of_nonneg (traceDensity_nonneg hb' u)]
  refine (traceDensity_upper hb' u).trans ?_
  rcases le_total u 1 with hu' | hu'
  · refine (mul_le_mul_of_nonneg_left (phi_le_one _) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    field_simp
    nlinarith
  · have ha := (div_le_div_of_nonneg_right (ratio_lower hb hu') (by norm_num : (0 : ℝ) ≤ 2)).trans
      (argument_lower hb hu')
    refine (mul_le_mul_of_nonneg_left (tail_le 4 (argument b u))
      (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    field_simp
    nlinarith

/-- Continuity in the radial parameter, including its left endpoint. -/
theorem continuous_traceDensity (b : ℝ) : Continuous (traceDensity b) := by
  have ha := continuous_logRadius b
  have hl := L_continuousOn.comp_continuous ha (fun u => (logRadius_pos _ _).le)
  have hd := D_continuousOn.comp_continuous ha (fun u => (logRadius_pos _ _).le)
  have hq := (ha.log (fun u => (logRadius_pos _ _).ne')).div hl
    (fun u => (L_pos (logRadius_pos _ _).le).ne')
  have hx : Continuous (fun u => scaleTime (exp b) * logRay b u) :=
    continuous_const.mul (continuous_logRay b)
  exact ((continuous_const.mul (hq.rpow_const (fun _ => .inr (by norm_num)))).mul
    (continuous_phi.comp (hx.mul hd))).mul
      (continuous_exp.comp (continuous_const.sub (continuous_R.comp hx)))

private theorem tendsto_ratio_small {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun b => logRadius b u / exp b) atTop (𝓝 0) := by
  simp_rw [ratio_eq]
  exact tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg
    (sub_neg.mpr (pow_lt_one₀ hu.le hu' (by decide : 4 ≠ 0))))

private theorem tendsto_ratio_large {u : ℝ} (hu : 1 < u) :
    Tendsto (fun b => logRadius b u / exp b) atTop atTop := by
  simp_rw [ratio_eq]
  exact tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
    (sub_pos.mpr (one_lt_pow₀ hu (by decide : 4 ≠ 0))))

/-- Below the cutoff only the logarithmic weight survives. -/
theorem tendsto_traceDensity_small {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun b => traceDensity b u) atTop (𝓝 4) := by
  have ha : Tendsto (fun b => logRadius b u) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (pow_pos hu 4))
  have hl := (tendsto_L_div_log.comp ha).inv₀ one_ne_zero
  simp only [Function.comp_def, inv_div, inv_one] at hl
  have hp := hl.rpow_const (p := 3 / 4) (.inl one_ne_zero)
  have hx : Tendsto (fun b => argument b u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_ratio_small hu hu') (.of_forall fun b => argument_nonneg b _) ?_
    exact (eventually_ge_atTop 0).mono fun _ hb =>
      argument_upper hb (pow_le_one₀ hu.le hu'.le)
  have hy : Tendsto (fun b => scaleTime (exp b) * logRay b u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx ?_ ?_
    · exact .of_forall fun _ => mul_nonneg (scaleTime_pos (exp_pos _)).le (logRay_nonneg _ _)
    · filter_upwards [eventually_ge_atTop 0] with b hb
      exact le_mul_of_one_le_right
        (mul_nonneg (scaleTime_pos (exp_pos _)).le (logRay_nonneg _ _))
        (one_le_D (one_le_logRadius hb u))
  have hh := ((hp.const_mul 4).mul (continuous_phi.continuousAt.tendsto.comp hx)).mul
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((continuous_R.continuousAt.tendsto.comp hy).const_sub 1))
  simpa [phi, tail, Function.comp_def, argument, traceDensity] using! hh

/-- Above the cutoff the polynomial localisation kills the limit. -/
theorem tendsto_traceDensity_large {u : ℝ} (hu : 1 < u) :
    Tendsto (fun b => traceDensity b u) atTop (𝓝 0) := by
  have ha : Tendsto (fun b => argument b u) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun _ hb =>
      argument_lower hb hu.le) ((tendsto_ratio_large hu).atTop_div_const (by norm_num))
  have hg := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
    ((tendsto_pow_atTop two_ne_zero).comp ha))).const_mul (4 : ℝ)
  rw [mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact (eventually_ge_atTop 0).mono fun _ hb => traceDensity_nonneg hb u
  · filter_upwards [eventually_ge_atTop 0] with b hb
    exact (traceDensity_upper hb u).trans
      (mul_le_mul_of_nonneg_left (tail_le 4 _) (by norm_num))

/-- Limit of the radial integral with the velocity scale written as `exp b`. -/
theorem tendsto_radialTrace_exp :
    Tendsto (fun b => radialTrace (scaleTime (exp b)) / b ^ (1 / 4 : ℝ)) atTop (𝓝 4) := by
  have h : Tendsto (fun b => ∫ u in Ioi (0 : ℝ), traceDensity b u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun _ => (4 : ℝ)) u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => 16 * (1 + u ^ 2)⁻¹)
      (.of_forall fun b => (continuous_traceDensity b).aestronglyMeasurable) ?_
      (integrable_inv_one_add_sq.const_mul _).integrableOn ?_
    · filter_upwards [eventually_ge_atTop 1] with b hb
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact traceDensity_bound hb hu
    · have hne : ∀ᵐ u : ℝ, u ≠ 1 := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with u hu hu'
      rcases lt_or_gt_of_ne hu' with hlt | hgt
      · rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu, hlt⟩)]
        exact tendsto_traceDensity_small hu hlt
      · rw [indicator_of_notMem (show u ∉ Ioo (0 : ℝ) 1 from fun hu => hgt.not_ge hu.2.le)]
        exact tendsto_traceDensity_large hgt
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hb => (trace_substitution hb).symm)

/-- Sharp radial asymptotic at the focus, in the remaining time variable. -/
theorem tendsto_radialTrace :
    Tendsto (fun s => radialTrace s / log (M s) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 4) := by
  refine (tendsto_radialTrace_exp.comp (tendsto_log_atTop.comp tendsto_M)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, exp_log (M_pos s), scaleTime_M hs]

/-- The exact coefficient multiplying the radial integral in §4.3. -/
theorem tendsto_trace_leading :
    Tendsto (fun s => 8 * π * radialTrace s / log (M s) ^ (1 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 (32 * π)) := by
  simpa only [show 8 * π * 4 = 32 * π by ring, mul_div_assoc] using
    tendsto_radialTrace.const_mul (8 * π)

end Landau.Singularity
