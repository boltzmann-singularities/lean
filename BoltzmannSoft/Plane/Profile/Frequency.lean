module

public import BoltzmannSoft.Plane.Profile.Ray
public import BoltzmannSoft.Plane.Angular.Polar

/-!
# Exact asymptotic for the planar central frequency

For Remark 4 (Dimension two) following §2.6 we evaluate the central
case of `eq:profile` (2.10), with the angular area 2π. We use
the radial change of variables on the entire exterior of the unit
ball and control the remaining bounded part by local integrability.

Main declarations `central_polar` and `central_frequency_limit`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace BoltzmannSoft.Plane

open RadialScale (velocity velocity_norm scale)

/-- Exact planar version of the coefficient of the central logarithm. -/
def centralCoefficient (k : Kernel) : ℝ :=
  2 * Real.pi * (centralCut k ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10))

/-- The area and the power of the central cutoff are both positive. -/
theorem centralCoefficient_pos (k : Kernel) : 0 < centralCoefficient k :=
  mul_pos (by positivity) (div_pos (Real.rpow_pos_of_pos (centralCut_bounds k).1 _) (by norm_num))

variable {k : Kernel} {d τ : ℝ} {f : Gas}

/-- The frequency is a genuine integral at all positive remaining times. -/
theorem ProfileControl.central_integrable (hf : ProfileControl k d f) (hτ : 0 < τ) :
    Integrable (fun w => speed k w * f (1 - τ) 0 w) := by
  simpa only [speed, zero_sub, norm_neg] using
    hf.ball.loss_integrable (sub_lt_self (1 : ℝ) hτ).ne 0 0

/-- The logarithmic integral after changing to polar coordinates in ℝ². -/
theorem central_polar (hf : ProfileControl k d f) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) :
    (∫ w in {w : Vel | 1 < ‖w‖}, speed k w * f (1 - τ) 0 w) / scale d τ =
      ∫ z in Ioi (0 : ℝ), ∫ ω : Dir, centralRayTerm k f d τ z ω
        ∂(volume : Measure Vel).toSphere := by
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hτ hτ')
  rw [RadialScale.exterior_velocity_integral (show Module.finrank ℝ Vel - 1 = 1 by simp [Vel])
    (hf.central_integrable hτ) hτ hτ', ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hr := Real.rpow_pos_of_pos hτ (-z)
  have hU : 0 < RadialScale.radialBracket τ z := by unfold RadialScale.radialBracket; positivity
  have hH := Real.log_pos (show 1 < Real.exp 1 + RadialScale.radialBracket τ z from
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU))
  have hbr : bracket (velocity z ω.val τ) = RadialScale.radialBracket τ z := by
    rw [bracket, velocity_norm z ω hτ]
    rfl
  unfold speed centralRayTerm profile scale RadialScale.weight
  simp only [hbr, velocity_norm z ω hτ]
  simpa only [div_self hr.ne', Real.one_rpow, mul_one] using
    RadialScale.ray_weight_algebra (γ := k.γ) (p := degree k)
      (u := f (1 - τ) 0 (velocity z ω.val τ)) 1 (by norm_num [degree]) hr hU hL hH hd hr.le

/-- The whole exterior has the exact central asymptotic. -/
theorem central_exterior_limit (hf : ProfileControl k d f) (hd : 0 < d) :
    Tendsto (fun τ => (∫ w in {w : Vel | 1 < ‖w‖}, speed k w * f (1 - τ) 0 w) / scale d τ)
      (𝓝[>] (0 : ℝ)) (𝓝 (centralCoefficient k)) := by
  have harea : (volume : Measure Vel).toSphere.real univ = 2 * Real.pi := by
    rw [Measure.real, sphere_area, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hc, hc'⟩ := centralCut_bounds k
  have hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hL : Tendsto (fun τ : ℝ => Real.log (τ⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  rw [centralCoefficient, ← harea]
  refine (RadialScale.integral_limit hc hc' (centralRayTerm k f d)
    (central_ray_measurable hf) ?_ ?_).congr' ?_
  · filter_upwards [hu, hL.eventually (eventually_ge_atTop 6), eventually_mem_nhdsWithin]
      with τ hu' hlog hτ
    exact fun _ hz ω => central_ray_bound hf hd hτ hu' hlog hz ω
  · have hz : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), 0 < z ∧ z ≠ centralCut k :=
      (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae (volume.ae_ne (centralCut k)))
    filter_upwards [hz] with z h
    exact central_ray_limit hf hd h.1 h.2
  · filter_upwards [hu, eventually_mem_nhdsWithin] with τ hu' hτ
    exact (central_polar hf hd hτ hu').symm

private theorem central_interior_limit (hf : ProfileControl k d f) (hd : 0 < d) :
    Tendsto (fun τ => (∫ w in {w : Vel | 1 < ‖w‖}ᶜ, speed k w * f (1 - τ) 0 w) / scale d τ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S := {w : Vel | 1 < ‖w‖}ᶜ
  have hi : IntegrableOn (speed k) S := by
    refine (speed_integrableOn_ball k 2).mono_set ?_
    intro w hw
    have hw' : ‖w‖ ≤ 1 := not_lt.mp hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw'.trans_lt (by norm_num)
  have hl := RadialScale.scale_atTop hd
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hl.const_div_atTop (∫ w in S, speed k w * (2 * d))))
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with τ hp
  rw [norm_div, Real.norm_of_nonneg hp.le]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le (hi.integrable.mul_const _)
    (ae_of_all _ fun w => ?_)) hp.le
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (speed_nonneg ..), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hf.ball.abs_le ..).trans
    (mul_le_of_le_one_right (by positivity) (envelope_le_one ..))) (speed_nonneg ..)

/-- Central case of (2.10) in the remark, with the factor 2π replacing 4π. -/
theorem central_frequency_limit (hf : ProfileControl k d f) (hd : 0 < d) :
    Tendsto (fun t => frequency k f t / scale d (1 - t)) (𝓝[<] (1 : ℝ))
      (𝓝 (centralCoefficient k)) := by
  have h := (central_exterior_limit hf hd).add (central_interior_limit hf hd)
  rw [add_zero] at h
  refine (h.comp RadialScale.tendsto_remaining_time).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hm : MeasurableSet {w : Vel | 1 < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  simp only [Function.comp_apply, ← add_div]
  rw [integral_add_compl hm (hf.central_integrable (sub_pos.mpr ht)), sub_sub_cancel]
  rfl

end BoltzmannSoft.Plane
