module

public import BoltzmannSoft.Angular.LogTail
public import BoltzmannSoft.Angular.Rearrangement

/-!
# Reducing the envelope to the scalar integral

Section 2.2, `eq:log` (2.6), and §2.3. The theorem `loss_gain_envelope_tail`
bounds both terms of W by a constant times the left side of (2.6). Rearrangement
removes all position and velocity restrictions. In particular c = 1 suffices. The
companion estimate `log_tail_bound` bounds the same scalar integral by the right
side.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace BoltzmannSoft

open AngularLog

private def liftedTail (t r : ℝ) : ℝ :=
  (Ici (2 : ℝ)).indicator (logTail 1 t) r / r ^ 2

private theorem liftedTail_integral {t : ℝ} (ht : t ≠ 1) :
    Integrable (fun u : Vel => liftedTail t ‖u‖) ∧
      (∫ u : Vel, liftedTail t ‖u‖) = Critical.area 3 * ∫ r in Ici 2, logTail 1 t r := by
  obtain ⟨_, _, hb⟩ := log_tail_bound zero_lt_one
  have hi := ((hb t ht).1.integrable_indicator measurableSet_Ici).integrableOn
    (s := Ioi 0)
  have he : EqOn (fun r : ℝ => r ^ 2 * liftedTail t r) ((Ici 2).indicator (logTail 1 t))
      (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    unfold liftedTail
    field_simp
  have hsub : Ici (2 : ℝ) ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := liftedTail t),
    integral_fun_norm_addHaar (volume : Measure Vel) (liftedTail t),
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Ici,
    inter_eq_self_of_subset_right hsub]
  exact ⟨hi.congr_fun he.symm measurableSet_Ioi, by unfold Critical.area; rw [mul_assoc]⟩

private theorem partner_tail (k : Kernel) (t : ℝ) (u : Vel) :
    ‖(0 : Vel) - u‖ ^ k.γ * envelope k t 0 u ≤ innerMass k 2 u + liftedTail t ‖u‖ := by
  rw [zero_sub, norm_neg]
  rcases lt_or_ge ‖u‖ 2 with h | h
  · rw [innerMass, indicator_of_mem (mem_ball_zero_iff.mpr h), liftedTail,
      indicator_of_notMem (show ‖u‖ ∉ Ici 2 from h.not_ge), zero_div, add_zero]
    exact mul_le_of_le_one_right (speed_nonneg k u) (envelope_le_one ..)
  refine le_add_of_nonneg_of_le (innerMass_nonneg ..) ?_
  have hp : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) h
  have hL := zero_lt_one.trans_le (one_le_tail_log h)
  have hV := bracket_pos u
  have hV' := profile_log_pos u
  have hb := Real.rpow_le_rpow hp.le (norm_le_bracket u) (degree_pos k).le
  have hl := Real.rpow_le_rpow hL.le
    (log_le_log (add_pos (exp_pos 1) hp) (add_le_add le_rfl (norm_le_bracket u)))
    (by norm_num : (0 : ℝ) ≤ 9 / 10)
  rw [liftedTail, indicator_of_mem (show ‖u‖ ∈ Ici 2 from h), logTail, neg_one_mul,
    neg_mul, envelope, focusY, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← mul_assoc, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [profile, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul hb hl (by positivity) (by positivity))
  rw [degree, Real.rpow_add hp, Real.rpow_ofNat]
  ring

/-- The envelope loss and gain are bounded uniformly by the integral
on the left of (2.6), with c = 1. -/
theorem loss_gain_envelope_tail (k : Kernel) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 1 → ∀ x v : Vel,
      max (loss k (envelope k) t x v) (gain k (envelope k) (envelope k) t x v) ≤
        C * (1 + ∫ r in Ici 2, logTail 1 t r) := by
  let A := ∫ u, innerMass k 2 u
  have ha : 0 ≤ A := integral_nonneg (innerMass_nonneg k _)
  have hs := Critical.area_nonneg 3
  refine ⟨2 * (A + Critical.area 3 + 1), by positivity, fun t ht x v => ?_⟩
  obtain ⟨hi, he⟩ := liftedTail_integral ht
  have hi' := innerMass_integrable k 2
  have h := (loss_envelope_rearrangement k ht x v).trans
    (integral_mono ((envelope_ball k).loss_integrable ht 0 0) (hi'.add hi) (partner_tail k t))
  simp only [Pi.add_apply] at h
  rw [integral_add hi' hi, he] at h
  have hL : 0 ≤ ∫ r in Ici 2, logTail 1 t r :=
    setIntegral_nonneg measurableSet_Ici fun _ hr => logTail_nonneg _ _ hr
  have hg := ((envelope_ball k).gain_majorant ht x v).2
  apply max_le <;>
    linarith only [h, hg, hL, ha, hs, mul_nonneg ha hL, mul_nonneg hs hL]

end BoltzmannSoft
