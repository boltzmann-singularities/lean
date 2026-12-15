module

public import BoltzmannBlowup.Mild.Attenuation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Partner velocity fibres for the high-speed attenuation

At γ = 1, time integration cancels the entire relative speed. This gives
an integrable majorant in partner velocity w. After fixing w, the
substitution λ = (1−s)r is one-dimensional. This allows two applications
of dominated convergence in §2.7 without first truncating the velocity.

§2.7, `eq:profile` (2.9). Main declarations `hardFibre_domination`, `reverse_time_integral`
and `hardFibre_eq_ray`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- Integrate the hard-sphere loss at a fixed partner velocity. -/
def hardFibre (f : Gas) (t : ℝ) (x v w : Vel) : ℝ :=
  ∫ s in Icc (0 : ℝ) t, ‖v - w‖ * f s (flight t s x v) w

/-- Absolute integrability of the product-space loss, and Fubini along
an arbitrary line up to the terminal time. -/
theorem hardFibre_fubini {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope .hard s y w)
    {t : ℝ} (ht : t ≤ 2) (x v : Vel) :
    Integrable (hardFibre f t x v) ∧
    (∫ s in Icc (0 : ℝ) t, loss .hard f s (flight t s x v) v) =
      ∫ w, hardFibre f t x v w := by
  let F := fun z : Vel × ℝ => ‖v - z.1‖ * f z.2 (flight t z.2 x v) z.1
  let μ := (volume : Measure Vel).prod (volume.restrict (Icc (0 : ℝ) t))
  have hm : Measurable F :=
    Measurable.mul (show Measurable (fun z : Vel × ℝ => ‖v - z.1‖) by fun_prop)
      (hf.comp (show Measurable (fun z : Vel × ℝ => (z.2,flight t z.2 x v,z.1)) by
        unfold flight
        fun_prop))
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 2 := Icc_subset_Icc le_rfl ht
  have hi : Integrable (lineLoss .hard t x v) μ :=
    (envelope_loss_on_line .hard t x v).1.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))
  have hs : ∀ᵐ z ∂μ, z.2 ∈ Icc 0 t := by
    have hsm : MeasurableSet {z : Vel × ℝ | z.2 ∈ Icc 0 t} := measurable_snd measurableSet_Icc
    apply (Measure.ae_prod_iff_ae_ae hsm).mpr
    exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc
  have hF : Integrable F μ := by
    refine (hi.const_mul D).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hs] with z hz
    simp only [F, lineLoss, Kernel.hard, Real.rpow_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (norm_nonneg _)]
    rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hb _ (hsub hz) _ _) (norm_nonneg _)
  refine ⟨hF.integral_prod_left, ?_⟩
  simp only [loss, Kernel.hard, Real.rpow_one]
  exact (integral_prod_symm _ hF).symm.trans (integral_prod _ hF)

/-- The same majorant works for every terminal time and velocity,
apart from the null diagonal v = w. -/
theorem hardFibre_domination {f : Gas} {D : ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope .hard s y w)
    (hD : 0 ≤ D) {t : ℝ} (ht : t ≤ 2) (x v : Vel) :
    ∀ᵐ w : Vel, ‖hardFibre f t x v w‖ ≤ (D * Real.sqrt Real.pi) * profile .hard w := by
  filter_upwards [volume.ae_ne v] with w hw
  have hc : Continuous (fun s => lineLoss .hard t x v (w,s)) := by
    simp only [lineLoss, envelope, partner_on_line]
    fun_prop
  have hi : IntegrableOn (fun s => lineLoss .hard t x v (w,s)) (Icc (0 : ℝ) 2) :=
    hc.integrableOn_Icc
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 2 := Icc_subset_Icc le_rfl ht
  have hp (s : ℝ) : 0 ≤ lineLoss .hard t x v (w,s) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (profile_pos .hard w).le (Real.exp_pos _).le)
  unfold hardFibre
  refine (norm_integral_le_of_norm_le ((hi.mono_set hsub).integrable.const_mul D) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [lineLoss, Kernel.hard, Real.rpow_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (norm_nonneg _)]
    rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hb _ (hsub hs) _ _) (norm_nonneg _)
  rw [integral_const_mul, mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD
  refine (setIntegral_mono_set hi (Eventually.of_forall hp) (ae_of_all volume hsub)).trans ?_
  have h := lineLoss_partner .hard t x v w hw
  simpa only [Kernel.hard, sub_self, Real.rpow_zero, one_mul] using h

/-- The change of times in §2.7, written with an indicator on λ > 0. -/
theorem reverse_time_integral (F : ℝ → ℝ) {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 < r) :
    (∫ s in Icc (0 : ℝ) t, F s) =
      ∫ a in Ioi (0 : ℝ), (Ioc ((1-t)*r) r).indicator
        (fun a => r⁻¹ * F (1-a/r)) a := by
  have hsub : Ioc ((1-t)*r) r ⊆ Ioi (0 : ℝ) :=
    fun _ ha => (mul_nonneg (sub_nonneg.mpr ht') hr.le).trans_lt ha.1
  have hle : (1-t)*r ≤ r := mul_le_of_le_one_left hr.le (sub_le_self _ ht)
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
    integral_const_mul, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_div F hr.ne' (1 : ℝ), smul_eq_mul,
    inv_mul_cancel_left₀ hr.ne', div_self hr.ne', sub_self, mul_div_cancel_right₀ _ hr.ne',
    sub_sub_cancel, intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

/-- The rescaled characteristic used in the inner dominated convergence. -/
def hardRay (f : Gas) (t r : ℝ) (x ω w : Vel) (a : ℝ) : ℝ :=
  (Ioc ((1-t)*r) r).indicator
    (fun b => (‖r • ω - w‖ / r) * f (1-b/r) (x + ((1-t)*r) • ω - b • ω) w) a

/-- In the rescaled fibre the time interval is contained in the positive ray. -/
theorem hardFibre_eq_ray (f : Gas) {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 < r)
    (x ω w : Vel) :
    hardFibre f t x (r • ω) w = ∫ a in Ioi (0 : ℝ), hardRay f t r x ω w a := by
  unfold hardFibre
  rw [reverse_time_integral _ ht ht' hr]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  have he : flight t (1-a/r) x (r • ω) = x + ((1-t)*r) • ω - a • ω := by
    unfold flight
    rw [smul_smul, show (t - (1-a/r))*r = a - (1-t)*r by field_simp; ring]
    module
  unfold hardRay
  by_cases ha : a ∈ Ioc ((1-t)*r) r
  · simp only [indicator_of_mem ha, he]
    ring
  · rw [indicator_of_notMem ha, indicator_of_notMem ha]

end BoltzmannBlowup
