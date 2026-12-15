module

public import BoltzmannBlowup.Mild.Collision
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Logarithmic growth near the focus and cubic decay at large times

After `eq:bounds` (2.6) in §2.3, split the frequency at the partner
radius M = |1 − t|⁻¹. The radial integral up to M is bounded by
4π (1 + log M). In the exterior the cubic decay cancels the change of
volume of the translated Gaussian. For |1 − t| ≥ 1 we integrate the
whole translated Gaussian, keeping its Jacobian. Theorems
`envelope_loss_log` and `envelope_loss_far` give the resulting bounds
uniformly in position and in the kernel.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace BoltzmannBlowup

/-- Radial mass density dominating the critical profile up to radius M. -/
private def logMass (M r : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => 1) r +
  (Ioc (1 : ℝ) M).indicator (fun x => x⁻¹) r

/-- Radial majorant before multiplication by the polar Jacobian. -/
private def logRadial (M r : ℝ) : ℝ := logMass M r / r ^ 2

private theorem logMass_integral {M : ℝ} (hM : 1 ≤ M) :
    IntegrableOn (logMass M) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), logMass M r) = 1 + Real.log M := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hsub : Ioc 1 M ⊆ Ioi (0 : ℝ) := fun _ h => zero_lt_one.trans h.1
  have h₁ : IntegrableOn ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h₂ : IntegrableOn ((Ioc (1 : ℝ) M).indicator (fun x => x⁻¹)) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      inter_eq_self_of_subset_left hsub]
    have h : ContinuousOn (fun x : ℝ => x⁻¹) (Icc 1 M) :=
      continuousOn_id.inv₀ (fun _ hx => (zero_lt_one.trans_le hx.1).ne')
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨h₁.add h₂, ?_⟩
  unfold logMass
  rw [integral_add h₁ h₂, setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self, inter_eq_self_of_subset_right hsub,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one,
    ← intervalIntegral.integral_of_le hM, integral_inv_of_pos zero_lt_one hpos,
    sub_zero,mul_one,div_one]

private theorem logRadial_integral {M : ℝ} (hM : 1 ≤ M) :
    Integrable (fun w : Vel => logRadial M ‖w‖) ∧
    (∫ w : Vel, logRadial M ‖w‖) = 4 * Real.pi * (1 + Real.log M) := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  have he : EqOn (fun r : ℝ => r ^ 2 * logRadial M r) (logMass M) (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    unfold logRadial
    field_simp
  obtain ⟨hi,hj⟩ := logMass_integral hM
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := logRadial M),
    integral_fun_norm_addHaar (volume : Measure Vel) (logRadial M), hd, hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he,hj]
  exact ⟨hi.congr_fun he.symm measurableSet_Ioi,by push_cast; ring⟩

private theorem logRadial_dominate {M g : ℝ} (hM : 1 ≤ M) {w : Vel} (hw : w ≠ 0)
    (hg : 0 ≤ g) (hg' : g ≤ 1) :
    profile .constant w * g ≤ logRadial M ‖w‖ + 1 / M ^ 3 * g := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hb : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  by_cases h : ‖w‖ ≤ M
  · refine (mul_le_of_le_one_right (profile_pos _ _).le hg').trans ?_
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold logRadial logMass
    by_cases h₁ : ‖w‖ ≤ 1
    · rw [indicator_of_mem (show ‖w‖ ∈ Ioc (0 : ℝ) 1 from ⟨hr,h₁⟩),
        indicator_of_notMem (show ‖w‖ ∉ Ioc (1 : ℝ) M from fun h => h.1.not_ge h₁),add_zero]
      refine (profile_le_one _ _).trans ?_
      exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by rw [one_mul]; exact pow_le_one₀ hr.le h₁)
    · have h₁' := lt_of_not_ge h₁
      rw [indicator_of_notMem (show ‖w‖ ∉ Ioc (0 : ℝ) 1 from fun h => h₁ h.2),
        indicator_of_mem (show ‖w‖ ∈ Ioc (1 : ℝ) M from ⟨h₁',h⟩),zero_add]
      refine (profile_le_cubic _ _).trans ?_
      rw [show ‖w‖⁻¹ / ‖w‖ ^ 2 = 1 / ‖w‖ ^ 3 by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le hb _)
  · have hlo : logRadial M ‖w‖ = 0 := by
      unfold logRadial logMass
      rw [indicator_of_notMem (show ‖w‖ ∉ Ioc (0 : ℝ) 1 from fun a => h (a.2.trans hM)),
        indicator_of_notMem (show ‖w‖ ∉ Ioc (1 : ℝ) M from fun a => h a.2),zero_add,zero_div]
    rw [hlo,zero_add]
    exact mul_le_mul_of_nonneg_right ((profile_le_cubic _ _).trans
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hpos.le ((le_of_not_ge h).trans hb) _))) hg

/-- The change of variable `w ↦ x + (1-t) • w` in the partner Gaussian.
The integral is finite away from the focus and its value is independent of `x`. -/
theorem focus_gaussian_change_of_variables {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    Integrable (fun w : Vel => Real.exp (-‖focusY t x w‖ ^ 2)) ∧
    (∫ w : Vel, Real.exp (-‖focusY t x w‖ ^ 2)) =
      (|1 - t| ^ 3)⁻¹ * ∫ w : Vel, Real.exp (-‖w‖ ^ 2) := by
  refine ⟨focus_gaussian_integrable ht x, ?_⟩
  let G := fun w : Vel => Real.exp (-‖w‖ ^ 2)
  let H := fun w : Vel => G (x + w)
  have he : (∫ w : Vel, H w) = ∫ w : Vel, G w := integral_add_left_eq_self G x
  change (∫ w : Vel, H ((1 - t) • w)) = _
  rw [Measure.integral_comp_smul volume H, he, show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul, abs_inv, abs_pow]

private theorem log_gaussian_cancel {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    (∫ w : Vel, 1 / (|1-t|⁻¹) ^ 3 * Real.exp (-‖focusY t x w‖ ^ 2)) =
      ∫ w : Vel, Real.exp (-‖w‖ ^ 2) := by
  have hn := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  rw [integral_const_mul, (focus_gaussian_change_of_variables ht x).2,
    inv_pow, one_div, inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hn.ne'), one_mul]

/-- Integrating the full partner Gaussian gives a cubic decay estimate
for every gas in the positive ball. It holds at every time except the focus. -/
theorem GasBall.loss_cubic {k : Kernel} {R t : ℝ} {f : Gas} (hf : GasBall k R f)
    (ht : t ≠ 1) (x v : Vel) :
    loss k f t x v ≤ R * (1 + ‖v‖) * (∫ w : Vel, Real.exp (-‖w‖ ^ 2)) / |1 - t| ^ 3 := by
  have hA : 0 ≤ R * (1 + ‖v‖) := mul_nonneg hf.radius_nonneg (by positivity)
  obtain ⟨hi, he⟩ := focus_gaussian_change_of_variables ht x
  refine (integral_mono (hf.loss_integrable ht x v) (hi.const_mul (R * (1 + ‖v‖)))
    (fun w => ?_)).trans_eq ?_
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (hf.lossTerm_gaussian t x v w).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos _).le (profile_le_one _ _)) hA)
  · rw [integral_const_mul, he, div_eq_mul_inv]
    ring

/-- The frequency of any element of the positive ball has at most
logarithmic growth at the exceptional time, uniformly in position. -/
theorem GasBall.loss_log {k : Kernel} {R t : ℝ} {f : Gas} (hf : GasBall k R f)
    (ht : t ∈ Icc (0 : ℝ) 2) (hne : t ≠ 1) (x v : Vel) :
    loss k f t x v ≤ R * (1 + ‖v‖) *
      (4 * Real.pi * (1 + |Real.log (|1 - t|)|) + ∫ w : Vel, Real.exp (-‖w‖ ^ 2)) := by
  let M := |1-t|⁻¹
  have hm : |1-t| ≤ 1 := _root_.abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hM : 1 ≤ M := by
    unfold M
    rw [← one_div,le_div_iff₀ hp,one_mul]
    exact hm
  have hL : Real.log M ≤ |Real.log (|1-t|)| := by
    rw [show M = |1-t|⁻¹ from rfl,Real.log_inv]
    exact neg_le_abs _
  let A := R * (1 + ‖v‖)
  have hA : 0 ≤ A := mul_nonneg hf.radius_nonneg (by positivity)
  let G := fun w : Vel => Real.exp (-‖focusY t x w‖ ^ 2)
  obtain ⟨hi,he⟩ := logRadial_integral hM
  have hg : Integrable (fun w => 1 / M ^ 3 * G w) :=
    (focus_gaussian_integrable hne x).const_mul _
  have hb : (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) ≤ᵐ[volume]
      fun w => A * (logRadial M ‖w‖ + 1 / M ^ 3 * G w) := by
    filter_upwards [volume.ae_ne (0 : Vel)] with w hw
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (hf.lossTerm_gaussian t x v w).trans (mul_le_mul_of_nonneg_left
      (logRadial_dominate hM hw (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) hA)
  refine (integral_mono_ae (hf.loss_integrable hne x v) ((hi.add hg).const_mul A) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hg,he]
  have he' : (∫ w, 1 / M ^ 3 * G w) = ∫ w : Vel, Real.exp (-‖w‖ ^ 2) :=
    log_gaussian_cancel hne x
  rw [he']
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hL) (by positivity)) le_rfl) hA

private theorem unit_envelope_ball (k : Kernel) : GasBall k 1 (envelope k) := by
  refine ⟨?_, fun t x v => ⟨(envelope_pos k t x v).le, by rw [one_mul]⟩⟩
  unfold BorelGas envelope profile bracket focusY
  fun_prop

/-- The estimate for ν_W in §2.3 after (2.6). The constant depends on
the velocity radius alone, including on both sides of time one. -/
theorem envelope_loss_log {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 →
      ∀ x v : Vel, ‖v‖ ≤ R →
        loss k (envelope k) t x v ≤ C * (1 + |Real.log (|1 - t|)|) := by
  let J := ∫ w : Vel, Real.exp (-‖w‖ ^ 2)
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(1 + R) * (4 * Real.pi + J),by positivity,fun k t ht hne x v hv => ?_⟩
  have h := (unit_envelope_ball k).loss_log ht hne x v
  rw [one_mul] at h
  refine h.trans ?_
  rw [mul_assoc (1 + R),add_mul (4 * Real.pi)]
  refine mul_le_mul (add_le_add le_rfl hv) (add_le_add le_rfl ?_) ?_ (by positivity)
  · exact le_mul_of_one_le_right hJ (le_add_of_nonneg_right (abs_nonneg _))
  · exact add_nonneg (by positivity) hJ

/-- The far-time estimate after (2.6), `eq:bounds`, in §2.3. The same
constant works for all admissible kernels and all positions on the
velocity ball of radius `R`. -/
theorem envelope_loss_far {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Kernel, ∀ t : ℝ, 1 ≤ |1 - t| →
      ∀ x v : Vel, ‖v‖ ≤ R →
        loss k (envelope k) t x v ≤ C / |1 - t| ^ 3 := by
  let J := ∫ w : Vel, Real.exp (-‖w‖ ^ 2)
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(1 + R) * (4 * Real.pi + J), by positivity, fun k t ht x v hv => ?_⟩
  have hne : t ≠ 1 := by
    intro he
    rw [he, sub_self, abs_zero] at ht
    exact zero_lt_one.not_ge ht
  have h := (unit_envelope_ball k).loss_cubic hne x v
  rw [one_mul] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul (add_le_add le_rfl hv)
    (le_add_of_nonneg_left (by positivity)) hJ (by positivity)) (by positivity))

end BoltzmannBlowup
