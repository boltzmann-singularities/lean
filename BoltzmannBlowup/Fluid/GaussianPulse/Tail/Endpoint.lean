module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Threshold
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Main
public import BoltzmannBlowup.Fluid.FocusTrace.Basic
public import BoltzmannBlowup.Fluid.Mild.Local

/-!
# Velocity moments at and away from the focus

The pointwise exponent after `eq:data` supplies a necessary and
sufficient integrability test at the focus of `eq:pulse`. Away from
that point the transported weight controls the zeroth and first
moments even on the terminal time slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {S : Packets} {N : ℕ} {ε T t d : ℝ} {x : Vel} {H : Gas} {b : Bool}

private theorem narrow_scale (hε : 0 < ε) (ha : t ≠ T ∨ x ≠ 0) :
    ∃ D > (0:ℝ), ∀ v, bracket v ^ transportB ≤
      D * bracket ((bracket v ^ transportB) • Y ε T t x v) := by
  by_cases ht : t = T
  · subst t
    have hx := norm_pos_iff.mpr (ha.resolve_left (not_not.mpr rfl))
    refine ⟨‖x‖⁻¹,by positivity,fun v => ?_⟩
    have hp := bracket_pos v
    simp only [Y,freeX,sub_self,zero_div,zero_smul,add_zero]
    have h := mul_le_mul_of_nonneg_left (norm_le_bracket ((bracket v ^ transportB) • x))
      (inv_nonneg.mpr hx.le)
    rwa [norm_smul_of_nonneg (by positivity),mul_comm _ ‖x‖,inv_mul_cancel_left₀ hx.ne'] at h
  refine ⟨1 + |((T-t)/ε)⁻¹| * (1+‖x‖),by positivity,fun v => ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le (one_le_bracket v)
    (by norm_num [transportB] : transportB ≤ 1)
  rw [Real.rpow_one] at h
  exact h.trans (Mild.local_bracket hε ht x v)

/-- A bound by the narrow weight ensures finiteness of the two observed
moments at every point other than the spacetime focus. -/
theorem finite_off_focus (h : Pulse.Bounds ε T 1 b H) (hε : 0 < ε)
    (ha : t ≠ T ∨ x ≠ 0) (j : ℕ) (hj : j ≤ 1) :
    Integrable (FocusTrace.weighted j H t x) := by
  obtain ⟨D,hD,hc⟩ := narrow_scale hε ha
  have hH : Continuous (H t x) :=
    (h.smooth t).continuous.comp (continuous_const.prodMk continuous_id)
  have hm : Continuous (FocusTrace.weighted j H t x) :=
    (continuous_id.norm.pow j).mul hH
  refine ((integrable_power (by norm_num : (3:ℝ) < 6)).const_mul (D ^ (8:ℝ))).mono'
    hm.aestronglyMeasurable (.of_forall fun v => ?_)
  have hp := bracket_pos v
  have hb := Gain.decay_compare (Real.rpow_pos_of_pos hp transportB) (bracket_pos _) hD
    (by norm_num : (0:ℝ) ≤ 8) (hc v)
  rw [← Real.rpow_mul hp.le,show transportB * -(8:ℝ) = -7 by norm_num [transportB]] at hb
  have hu := h.value t x v
  rw [one_mul,narrow] at hu
  have hq := Gain.decay_le_one (by norm_num [decayP] : 0 ≤ decayP) v
  have hn := hu.trans ((mul_le_of_le_one_left
    (Real.rpow_nonneg (bracket_pos _).le _) hq).trans hb)
  have hj' : ‖v‖^j ≤ bracket v := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) j).trans ?_
    exact (pow_le_pow_right₀ (one_le_bracket v) hj).trans_eq (pow_one _)
  rw [FocusTrace.weighted,Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (h.nonneg _ _ _))]
  refine (mul_le_mul hj' hn (h.nonneg _ _ _) hp.le).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  rw [show -(6:ℝ) = 1 + -(7:ℝ) by norm_num,Real.rpow_add hp,Real.rpow_one]

/-- At the focus a moment is infinite as soon as its order reaches
the critical exponent. The physical incoming position there is zero. -/
theorem Controls.infinite (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (T : ℝ) (j : ℕ) (hj : d / (1+speedPower) ≤ (j:ℝ)) :
    FocusTrace.Infinite T j (series ε T S d N) := by
  have hh := infinite_ray (hN.sharp hε hd T T) (j := j)
    (by simpa only [order,add_sub_cancel_left] using hj)
  simpa only [FocusTrace.Infinite,FocusTrace.weighted,VelocityTail.ray,sub_self,
    zero_div,zero_smul,neg_zero] using hh

private theorem central_of_peak {j : ℕ} (hf : Continuous (Function.uncurry (H T)))
    (h₀ : ∀ x v, 0 ≤ H T x v) (hm : (∫⁻ v, peakValue (j:ℝ) (H T) v) ≠ ⊤) :
    Integrable (FocusTrace.weighted j H T 0) := by
  have hc : Continuous (FocusTrace.weighted j H T 0) := by
    exact (continuous_id.norm.pow j).mul (hf.comp (continuous_const.prodMk continuous_id))
  have hn (v : Vel) : 0 ≤ FocusTrace.weighted j H T 0 v :=
    mul_nonneg (by positivity) (h₀ 0 v)
  refine (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable (.of_forall hn)).mp
    (ne_top_of_le_ne_top hm (lintegral_mono fun v => le_iSup_of_le 0
      (ENNReal.ofReal_le_ofReal ?_)))
  rw [Real.rpow_natCast,abs_of_nonneg (h₀ 0 v)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) _) (h₀ 0 v)

/-- Integrability at the focus, including the sharp test at equality. -/
theorem Controls.central_iff (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (T : ℝ) (j : ℕ) :
    Integrable (FocusTrace.weighted j (series ε T S d N) T 0) ↔
      (j:ℝ) < d / (1+speedPower) := by
  refine ⟨fun hi => lt_of_not_ge fun hj => (hN.infinite hε hd T j hj).not_integrable hi,?_⟩
  intro hj
  have hm := (peak_finite_iff (hN.sharp hε hd T T) (j:ℝ)).mpr
    (by simpa only [order,add_sub_cancel_left] using hj)
  exact central_of_peak (hN.valid.series_smooth hε T d T).continuous
    (hN.series_nonneg hε T T) hm

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
