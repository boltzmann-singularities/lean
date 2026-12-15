module

public import BoltzmannBlowup.Singularity.LowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Divergent radial integral for the stationary frequency

Theorem `IsMildFixedPoint.origin_frequency_lower` proves the quantitative
lower bound in §2.6 before (2.8), `eq:remainder`. The radial integration
is explicit and `origin_mass_tendsto` proves divergence in the original
time variable. This supplies the integral proof of (1.3), `eq:sing`,
in addition to the Fatou argument in `Singularity.Nonlinear`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology

namespace BoltzmannBlowup

private theorem origin_mass_integrable (R : ℝ) : IntegrableOn originMass (Icc 2 R) := by
  have hr (r : ℝ) (h : r ∈ Icc 2 R) : 1 < r := lt_of_lt_of_le (by norm_num) h.1
  have hℓ : ContinuousOn log (Icc 2 R) :=
    continuousOn_id.log fun r h => (zero_lt_one.trans (hr r h)).ne'
  have h : ContinuousOn originMass (Icc 2 R) := by
    refine continuousOn_const.div
      (continuousOn_id.mul (hℓ.rpow_const fun _ _ => Or.inr (by norm_num : (0 : ℝ) ≤ 9 / 10))) ?_
    intro r h
    exact (mul_pos (zero_lt_one.trans (hr r h)) (Real.rpow_pos_of_pos (log_pos (hr r h)) _)).ne'
  exact h.integrableOn_Icc

/-- Exact evaluation of the radial integral in §2.6. -/
theorem origin_mass_integral {R : ℝ} (hR : 2 ≤ R) :
    (∫ r in (2 : ℝ)..R, originMass r) =
      log R ^ (1 / 10 : ℝ) / (1 / 10) - log 2 ^ (1 / 10 : ℝ) / (1 / 10) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => log r ^ (1 / 10 : ℝ) /
    (1 / 10)) ?_ ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (origin_mass_integrable R))
  intro r hr
  rw [uIcc_of_le hR] at hr
  have hr₁ : 1 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr₀ := zero_lt_one.trans hr₁
  have hl := log_pos hr₁
  have h := ((Real.hasDerivAt_log hr₀.ne').rpow_const (p := 1 / 10)
    (Or.inl hl.ne')).div_const (1 / 10)
  rw [show (1 / 10 : ℝ) - 1 = -(9 / 10) by norm_num, Real.rpow_neg hl.le,
    show r⁻¹ * (1 / 10) * (log r ^ (9 / 10 : ℝ))⁻¹ / (1 / 10) = originMass r by
      unfold originMass; ring] at h
  exact h

/-- The time remaining until the focus tends to zero through positive values. -/
theorem tendsto_remaining_time :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sub_self] using
      (show Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) from
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht

/-- The radial lower integral itself tends to infinity as the focus is approached. -/
theorem origin_mass_tendsto :
    Tendsto (fun t : ℝ => ∫ r in (2 : ℝ)..√((1 - t)⁻¹), originMass r)
      (𝓝[<] 1) atTop := by
  have hR : Tendsto (fun t : ℝ => √((1 - t)⁻¹)) (𝓝[<] 1) atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp tendsto_remaining_time)
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp (tendsto_log_atTop.comp hR)
  refine (tendsto_atTop_add_const_right _ (-(log 2 ^ (1 / 10 : ℝ) / (1 / 10)))
    (h.atTop_div_const (by norm_num : (0 : ℝ) < 1 / 10))).congr' ?_
  filter_upwards [hR.eventually (eventually_ge_atTop 2)] with t ht
  exact (origin_mass_integral ht).symm

/-- The radial annulus integrand before multiplication by its Jacobian. -/
private def originRadial (R r : ℝ) : ℝ := (Icc (2 : ℝ) R).indicator originMass r / r ^ 2

private theorem origin_radial_integral {R : ℝ} (hR : 2 ≤ R) :
    Integrable (fun w : Vel => originRadial R ‖w‖) ∧
      (∫ w : Vel, originRadial R ‖w‖) = 4 * π * ∫ r in (2 : ℝ)..R, originMass r := by
  have hsub : Icc (2 : ℝ) R ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h.1
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  have he : EqOn (fun r : ℝ => r ^ 2 * originRadial R r)
      ((Icc (2 : ℝ) R).indicator originMass) (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    unfold originRadial
    field_simp
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := originRadial R),
    integral_fun_norm_addHaar (volume : Measure Vel) (originRadial R), hd, hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hR]
  refine ⟨?_, by push_cast; ring⟩
  have hi : IntegrableOn ((Icc (2 : ℝ) R).indicator originMass) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet,
      inter_eq_self_of_subset_left hsub]
    exact origin_mass_integrable R
  exact hi.congr_fun he.symm measurableSet_Ioi

/-- The lower bound for ν at the origin in §2.6. The coefficient and
the interval on which it applies are independent of the kernel and d. -/
theorem IsMildFixedPoint.origin_frequency_lower {k : Kernel} {f : Gas} {d t : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (ht : t ∈ Ico (0 : ℝ) 1) (hR : 2 ≤ √((1 - t)⁻¹)) :
    (barrierFactor * exp (-37) * (π / 12)) * d *
      (∫ r in (2 : ℝ)..√((1 - t)⁻¹), originMass r) ≤ frequency k f t := by
  let R := √((1 - t)⁻¹)
  let C := barrierFactor * exp (-37) * d
  have hC : 0 < C := mul_pos (mul_pos barrier_factor_pos (exp_pos _)) hd
  obtain ⟨hi, he⟩ := origin_radial_integral hR
  have hj : Integrable (fun w => speed k w * f t 0 w) := by
    simpa only [speed, zero_sub, norm_neg] using hf.1.loss_integrable ht.2.ne 0 0
  have hb (w : Vel) : C / 48 * originRadial R ‖w‖ ≤ speed k w * f t 0 w := by
    unfold originRadial
    by_cases hw : ‖w‖ ∈ Icc (2 : ℝ) R
    · rw [indicator_of_mem hw]
      refine (mul_le_mul_of_nonneg_left (origin_mass_lower k hw.1)
        (by positivity : 0 ≤ C / 48)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hf.shell_lower hd hs ht hw.1 hw.2) (speed_nonneg k w)
      exact le_trans (le_of_eq (by unfold C; ring)) h
    rw [indicator_of_notMem hw, zero_div, mul_zero]
    exact mul_nonneg (speed_nonneg k _) (hf.1.nonneg _ _ _)
  have h := integral_mono (hi.const_mul (C / 48)) hj hb
  rw [integral_const_mul, he] at h
  exact le_trans (le_of_eq (by unfold C; ring)) h

end BoltzmannBlowup
