module

public import BoltzmannSoft.Plane.Characteristics.Envelope
public import BoltzmannSoft.Plane.Mild.Profiles
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The global line threshold in dimension two

The dimension-two remark following §2.6 requires p = 2 + γ > 1
for (2.1), `eq:line`, on the half-line. For the converse we restrict
to the stationary characteristic and partner velocities of radius
below 1/t. The resulting lower bound is proportional to t^(−2−γ),
including the logarithmically divergent endpoint γ = −1.

Main declarations `envelope_loss_large_time_lower`,
`envelope_loss_not_integrable` and `envelope_line_estimate_Ici_iff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric

namespace BoltzmannSoft.Plane

private theorem small_velocity_envelope (k : Kernel) {t : ℝ} (ht : 2 ≤ t)
    {e w : Vel} (he : ‖e‖ = 1) (hw : ‖w‖ ≤ t⁻¹) :
    profile k e * Real.exp (-1) ≤ envelope k t 0 w := by
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_two ht
  have hw' : ‖w‖ ≤ ‖e‖ := he.symm ▸ hw.trans (inv_le_one_of_one_le₀ (by linarith))
  have hY : ‖focusY t 0 w‖ ≤ 1 := by
    rw [focusY, zero_add, norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith : 1 - t ≤ 0)]
    exact (mul_le_mul (by linarith : -(1 - t) ≤ t) hw (norm_nonneg _) ht'.le).trans_eq
      (mul_inv_cancel₀ ht'.ne')
  have hY' := pow_le_pow_left₀ (norm_nonneg _) hY 2
  rw [one_pow] at hY'
  exact mul_le_mul (profile_antitone_norm k hw') (Real.exp_le_exp.mpr (neg_le_neg hY'))
    (Real.exp_pos _).le (profile_pos k _).le

/-- A lower bound uniform over the entire tail at the stationary
characteristic, valid also for γ ≤ −1. -/
theorem envelope_loss_large_time_lower (k : Kernel) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 2 ≤ t →
      a * t ^ (-2 - k.γ) ≤ loss k (envelope k) t 0 0 := by
  obtain ⟨e,he⟩ := exists_norm_eq Vel zero_le_one
  let c := profile k e * Real.exp (-1)
  have hc : 0 < c := mul_pos (profile_pos k e) (Real.exp_pos _)
  refine ⟨Real.pi * c, mul_pos Real.pi_pos hc, ?_⟩
  intro t ht
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_two ht
  have hi := (envelope_ball k).loss_integrable (t := t) (by linarith) 0 0
  have hn : 0 ≤ᵐ[volume] (fun w : Vel => ‖(0 : Vel) - w‖ ^ k.γ * envelope k t 0 w) :=
    ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (envelope_pos ..).le
  have hb : (∫ _ in ball (0 : Vel) t⁻¹, (t⁻¹) ^ k.γ * c) ≤
      loss k (envelope k) t 0 0 := by
    refine le_trans ?_ (setIntegral_le_integral (s := ball (0 : Vel) t⁻¹) hi hn)
    refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0 : Vel))]
      with w hw hw'
    have hw₁ : ‖w‖ ≤ t⁻¹ := by simpa only [dist_zero_right] using (mem_ball.mp hw).le
    have hp := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hw') hw₁ k.nonpos
    change (t⁻¹) ^ k.γ * c ≤ ‖(0 : Vel) - w‖ ^ k.γ * envelope k t 0 w
    rw [zero_sub,norm_neg]
    exact mul_le_mul hp (small_velocity_envelope k ht he hw₁) hc.le
      (Real.rpow_nonneg (norm_nonneg _) _)
  refine le_trans (le_of_eq ?_) hb
  rw [setIntegral_const, smul_eq_mul,Measure.real,EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr ht'.le),
    ENNReal.toReal_ofReal Real.pi_pos.le, sub_eq_add_neg, Real.rpow_add ht',
    Real.rpow_neg ht'.le, Real.rpow_neg ht'.le, Real.inv_rpow ht'.le]
  norm_num [Real.rpow_ofNat]
  ring

private theorem nonintegrable_of_envelope_loss {k : Kernel} (hγ : k.γ ≤ -1)
    {F : ℝ → ℝ} (hb : ∀ s, loss k (envelope k) s 0 0 ≤ F s) :
    ¬ IntegrableOn F (Ici 0) := by
  intro hi
  have sub : Ioi (2 : ℝ) ⊆ Ici 0 := fun _ h => zero_le_two.trans (le_of_lt h)
  obtain ⟨a,ha,h⟩ := envelope_loss_large_time_lower k
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -2 - k.γ) (by linarith)
    (((hi.mono_set sub).integrable.const_mul a⁻¹).mono' (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub hs) _)]
  exact (le_inv_mul_iff₀ ha).mpr ((h s (le_of_lt hs)).trans (hb s))

/-- Below and at the threshold the loss term alone prevents a finite
global line estimate, even at x = v = 0. -/
theorem envelope_loss_not_integrable {k : Kernel} (hγ : k.γ ≤ -1) :
    ¬ IntegrableOn (fun s => loss k (envelope k) s 0 0) (Ici (0 : ℝ)) :=
  nonintegrable_of_envelope_loss hγ (fun _ => le_rfl)

/-- Sharp criterion for the global version of (2.1) at each admissible
decay exponent κ. The condition p > 1 is equivalent to γ > −1. -/
theorem envelope_line_estimate_Ici_iff (k : Kernel) {κ : ℝ}
    (hκ : 0 < κ) (hu : κ < min 1 (degree k)) :
    (∃ C : ℝ, ∀ t : ℝ, ∀ x v : Vel,
      IntegrableOn (fun s => loss k (envelope k) s (flight t s x v) v +
        gain k (envelope k) (envelope k) s (flight t s x v) v /
          envelope k s (flight t s x v) v) (Ici (0 : ℝ)) ∧
      (∫ s in Ici (0 : ℝ), loss k (envelope k) s (flight t s x v) v +
        gain k (envelope k) (envelope k) s (flight t s x v) v /
          envelope k s (flight t s x v) v) ≤ C * bracket v ^ (-κ)) ↔ 1 < degree k := by
  constructor
  · rintro ⟨_,h⟩
    by_contra hp
    have hγ : k.γ ≤ -1 := by unfold degree at hp; linarith
    refine nonintegrable_of_envelope_loss hγ ?_ (h 0 0 0).1
    intro s
    simp only [flight,smul_zero,sub_zero]
    exact le_add_of_nonneg_right (div_nonneg ((envelope_ball k).gain_nonneg ..)
      (envelope_pos ..).le)
  · intro hp
    have hγ : -1 < k.γ := by unfold degree at hp; linarith
    exact ⟨2 * lineBound k.γ k.T κ, fun t x v => envelope_line_integral_Ici k t x v hγ hκ hu⟩

end BoltzmannSoft.Plane
