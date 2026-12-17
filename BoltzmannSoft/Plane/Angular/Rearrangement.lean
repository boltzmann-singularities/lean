module

public import BoltzmannSoft.Angular.Layercake
public import BoltzmannSoft.Plane.Angular.Log
public import BoltzmannSoft.Plane.Mild.Profiles

/-!
# A uniform logarithmic bound on loss and gain

Remark 4 on dimension two. Sections 2.2–2.3, `eq:log` (2.6). Theorem
`loss_envelope_rearrangement` gives the maximum of the loss of W at the origin at
every time away from the focus. By `loss_gain_log`, the logarithmic estimate at
the origin bounds both terms uniformly in position and velocity, with linear
dependence on the envelope amplitude for loss and quadratic dependence for gain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace BoltzmannSoft.Plane

open Rearrangement

/-- The singular speed, decreasing away from the origin. -/
theorem speed_radial (k : Kernel) : Radial (speed k) :=
  ⟨speed_measurable k, speed_nonneg k, fun _ _ hu _ h =>
    Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hu) h k.nonpos⟩

/-- The radially decreasing velocity profile. -/
theorem profile_radial (k : Kernel) : Radial (profile k) :=
  ⟨(profile_contDiff k).continuous.measurable, fun u => (profile_pos k u).le,
    fun _ _ _ _ h => profile_antitone_norm k h⟩

private theorem gaussian_radial (s : ℝ) :
    Radial (fun u : Vel => Real.exp (-‖s • u‖ ^ 2)) := by
  refine ⟨by fun_prop, fun _ => (Real.exp_pos _).le, ?_⟩
  intro u w _ _ h
  rw [Real.exp_le_exp, neg_le_neg_iff, norm_smul, norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (norm_nonneg _)) 2

/-- For each t ≠ 1 the loss of the envelope is largest at x = v = 0. -/
theorem loss_envelope_rearrangement (k : Kernel) {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    loss k (envelope k) t x v ≤ loss k (envelope k) t 0 0 := by
  have hp (y z : Vel) : 0 ≤ᵐ[volume] (fun u => ‖z - u‖ ^ k.γ * envelope k t y u) :=
    ae_of_all _ fun u => mul_nonneg (speed_nonneg k _) (envelope_pos k _ _ _).le
  have h₀ := envelope_ball k
  apply (ENNReal.ofReal_le_ofReal_iff (h₀.loss_nonneg t 0 0)).mp
  rw [loss, loss, ofReal_integral_eq_lintegral_ofReal (h₀.loss_integrable ht x v) (hp x v),
    ofReal_integral_eq_lintegral_ofReal (h₀.loss_integrable ht 0 0) (hp 0 0)]
  have he (w : Vel) : (1 - t) • (w + (1 - t)⁻¹ • x) = x + (1 - t) • w := by
    rw [smul_add, smul_inv_smul₀ (sub_ne_zero.mpr ht.symm), add_comm]
  simpa only [speed, envelope, focusY, he, zero_add, zero_sub, norm_neg, id] using
    lintegral_rearrangement_three (speed_radial k) (profile_radial k) (gaussian_radial (1-t))
      (Measure.measurePreserving_sub_left volume v) (MeasurePreserving.id volume)
      (measurePreserving_add_right volume ((1 - t)⁻¹ • x))

private theorem log_clip {s : ℝ} (hs : 0 < s) :
    (Real.log (min 1 s)⁻¹) ^ (1 - 9 / 10 : ℝ) ≤ |Real.log s| ^ (1 - 9 / 10 : ℝ) := by
  have hp : 0 < min 1 s := lt_min zero_lt_one hs
  apply Real.rpow_le_rpow (Real.log_nonneg ((one_le_inv₀ hp).mpr (min_le_left _ _))) _
    (by norm_num)
  rcases le_total 1 s with h | h
  · rw [min_eq_left h, inv_one, Real.log_one]
    exact abs_nonneg _
  · rw [min_eq_right h, Real.log_inv]
    exact neg_le_abs _

/-- Uniform version of (2.6). The cutoff scale may be capped at one. -/
theorem loss_envelope_log (k : Kernel) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 1 → ∀ x v : Vel,
      loss k (envelope k) t x v ≤ C * (1 + |Real.log (|1 - t|)| ^ (1 - 9 / 10 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := log_gaussian_bound k (c := 1) zero_lt_one
  refine ⟨C, hC, fun t ht x v => (loss_envelope_rearrangement k ht x v).trans ?_⟩
  have hp := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  let τ := min 1 |1 - t|
  have hτ : 0 < τ := lt_min zero_lt_one hp
  obtain ⟨hi, hI⟩ := hb τ hτ (min_le_left _ _)
  refine le_trans ?_ (hI.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (log_clip hp)) hC.le))
  refine integral_mono ((envelope_ball k).loss_integrable ht 0 0) hi ?_
  intro u
  simp only [zero_sub, norm_neg, envelope, focusY, zero_add, norm_smul, Real.norm_eq_abs,
    mul_pow, one_mul, neg_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (speed_nonneg k u) (profile_pos k u).le)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le (min_le_right _ _) 2) (sq_nonneg _)

/-- Loss and gain are at most logarithmically singular for every gas
in the ball. Both inequalities are uniform in position and velocity. -/
theorem loss_gain_log (k : Kernel) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Gas} {D : ℝ}, GasBall k D f → ∀ t : ℝ, t ≠ 1 → ∀ x v : Vel,
      loss k f t x v ≤ D * C * (1 + |Real.log (|1 - t|)| ^ (1 - 9 / 10 : ℝ)) ∧
      gain k f f t x v ≤ D ^ 2 * 2 * C * (1 + |Real.log (|1 - t|)| ^ (1 - 9 / 10 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := loss_envelope_log k
  refine ⟨C, hC, fun {f D} hf t ht x v => ?_⟩
  have h := hb t ht x v
  constructor
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hf.radius_nonneg)
    rw [loss, loss, ← integral_const_mul]
    refine integral_mono (hf.loss_integrable ht _ _) (((envelope_ball k).loss_integrable
      ht _ _).const_mul D) fun u => ?_
    rw [mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hf.le _ _ _) (speed_nonneg k _)
  · rw [mul_assoc _ C, sq]
    exact (hf.gain_majorant ht x v).2.trans (mul_le_mul_of_nonneg_left h
      (mul_nonneg (mul_self_nonneg D) (by norm_num)))

end BoltzmannSoft.Plane
