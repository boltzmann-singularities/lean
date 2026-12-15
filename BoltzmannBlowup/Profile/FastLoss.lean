module

public import BoltzmannBlowup.Mild.Attenuation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The high-speed attenuation in §2.7 for γ < 1

Uniformity in the terminal position, starting time and ending time follows
from (2.3). On the bounded partner ball the relative speed is at least
half the incoming speed. Its negative power tends to zero for each fixed
γ < 1. This gives a limit even when the gas is only Borel measurable.

§2.7, `eq:profile` (2.9). Main declarations `lossKernel_atTop`, `envelope_loss_by_kernel` and
`attenuation_atTop_of_lt_one`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

/-- The untruncated translated loss integral after time integration. -/
def lossKernel (k : Kernel) (v : Vel) : ℝ :=
  ∫ w : Vel, ‖v - w‖ ^ (k.γ - 1) * profile k w

/-- The weight in the untruncated translated loss integral is integrable. -/
theorem lossKernel_integrable (k : Kernel) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ ^ (k.γ - 1) * profile k w) := by
  have h := (loss_tail k v zero_lt_one).1
  have hu : {w : Vel | 1 ≤ bracket w} = univ := by
    refine eq_univ_of_forall fun w => ?_
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖w‖))
  rwa [hu, integrableOn_univ] at h

/-- Separate the large-partner tail from the bounded-velocity region. -/
theorem lossKernel_split (k : Kernel) (v : Vel) {M : ℝ}
    (hM : 0 < M) (hv : 2 * M ≤ ‖v‖) :
    lossKernel k v ≤ 16 * Real.pi / M +
      volume.real (Metric.ball (0 : Vel) M) * (‖v‖ / 2) ^ (k.γ - 1) := by
  let S := {w : Vel | M ≤ bracket w}
  have hs : MeasurableSet S := by
    unfold S bracket
    exact measurableSet_le measurable_const (by fun_prop)
  have hsub : Sᶜ ⊆ Metric.ball (0 : Vel) M := by
    intro w hw
    have h : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    rw [Metric.mem_ball, dist_zero_right]
    exact h.trans_lt (lt_of_not_ge hw)
  have hfin : volume (Metric.ball (0 : Vel) M) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  have hC : IntegrableOn (fun _ : Vel => (‖v‖ / 2) ^ (k.γ - 1)) Sᶜ :=
    integrableOn_const ((measure_mono hsub).trans_lt hfin.lt_top).ne
  have hp : 0 < ‖v‖ / 2 := by linarith only [hM, hv]
  have hn := Real.rpow_nonneg hp.le (k.γ - 1)
  unfold lossKernel
  rw [← integral_add_compl hs (lossKernel_integrable k v)]
  refine add_le_add (loss_tail k v hM).2 ?_
  refine (setIntegral_mono_on (lossKernel_integrable k v).integrableOn hC hs.compl ?_).trans ?_
  · intro w hw
    have hw' := hsub hw
    rw [Metric.mem_ball, dist_zero_right] at hw'
    have hd : ‖v‖ / 2 ≤ ‖v - w‖ := by linarith only [hv, hw', norm_sub_norm_le v w]
    have hU : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hb : profile k w ≤ 1 := by
      have hdeg : 0 ≤ degree k := add_nonneg (by norm_num) k.nonneg
      refine (hard_profile_le k w).trans ?_
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow hU hdeg)
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hp hd (sub_nonpos.mpr k.le_one)) (profile_pos k w).le).trans
        (mul_le_of_le_one_right hn hb)
  · rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_mono hsub hfin) hn

/-- Vanishing of the loss majorant as the relative exponent stays
strictly below one and the incoming speed tends to infinity. -/
theorem lossKernel_atTop {ι : Type*} {l : Filter ι} (k : Kernel)
    (hk : k.γ < 1) {V : ι → Vel} (hv : Tendsto (fun i => ‖V i‖) l atTop) :
    Tendsto (fun i => lossKernel k (V i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le ?_, ?_⟩
  · exact integral_nonneg fun w =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (profile_pos k w).le
  intro b hb
  have hb' : 0 < b / 2 := by positivity
  have hid : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have htail := hid.const_div_atTop (16 * Real.pi)
  obtain ⟨M, hM, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (htail.eventually (gt_mem_nhds hb'))).exists
  have hdecay : Tendsto (fun i => (‖V i‖ / 2) ^ (k.γ - 1)) l (𝓝 0) := by
    rw [show k.γ - 1 = -(1 - k.γ) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).comp
      (hv.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hc := hdecay.const_mul (volume.real (Metric.ball (0 : Vel) M))
  rw [mul_zero] at hc
  filter_upwards [hv.eventually (eventually_ge_atTop (2 * M)),
    hc.eventually (gt_mem_nhds hb')] with i hi hc'
  exact (lossKernel_split k (V i) hM hi).trans_lt
    ((add_lt_add hsmall hc').trans_eq (add_halves b))

/-- Estimate the time integral before taking the supremum over v. -/
theorem envelope_loss_by_kernel (k : Kernel) (t : ℝ) (x v : Vel) :
    (∫ s in Icc (0 : ℝ) 2, loss k (envelope k) s (flight t s x v) v) ≤
      Real.sqrt Real.pi * lossKernel k v := by
  have hi := (envelope_loss_on_line k t x v).1
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  unfold lossKernel
  rw [← integral_const_mul]
  exact he.le.trans (integral_mono_ae hi.integral_prod_left
    ((lossKernel_integrable k v).const_mul (Real.sqrt Real.pi))
    ((volume.ae_ne v).mono fun w hw => lineLoss_partner k t x v w hw))

/-- For γ < 1 the attenuation converges to one on every family of
free trajectories with speeds tending to infinity. -/
theorem attenuation_atTop_of_lt_one {ι : Type*} {l : Filter ι} (k : Kernel)
    (hk : k.γ < 1) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hn : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ f s y w)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ι → ℝ} {X V : ι → Vel}
    (hu : ∀ᶠ i in l, 0 ≤ u i) (ht : ∀ᶠ i in l, t i ≤ 2)
    (hv : Tendsto (fun i => ‖V i‖) l atTop) :
    Tendsto (fun i => attenuation k f (u i) (t i) (X i) (V i)) l (𝓝 1) := by
  let J := fun i => ∫ s in Icc (u i) (t i), loss k f s (flight (t i) s (X i) (V i)) (V i)
  have hK := ((lossKernel_atTop k hk hv).const_mul (Real.sqrt Real.pi)).const_mul D
  rw [mul_zero, mul_zero] at hK
  have hJ : Tendsto J l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK ?_ ?_
    · filter_upwards [hu,ht] with i hui hti
      exact integrated_loss_nonneg k hn hui hti (X i) (V i)
    filter_upwards [hu,ht] with i hui hti
    have hi := (weighted_loss_integrable k hf hb (t i) (X i) (V i)).integrable.abs
    have he := (envelope_loss_on_line k (t i) (X i) (V i)).2.1.integrable
    have hsub : Icc (u i) (t i) ⊆ Icc 0 2 := Icc_subset_Icc hui hti
    have hdom := (weighted_loss_ae k hf hb (t i) (X i) (V i)).mono fun _ hs => hs.2
    unfold J
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
      (ae_of_all volume hsub)).trans ?_
    refine (integral_mono_ae hi (he.const_mul D) hdom).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (envelope_loss_by_kernel k (t i) (X i) (V i)) hD
  have hneg := hJ.neg
  rw [neg_zero] at hneg
  exact Real.tendsto_exp_nhds_zero_nhds_one.comp hneg

end BoltzmannBlowup
