module

public import BoltzmannBlowup.Phase.Time

/-!
# Free transport on the Fourier side at all real Sobolev orders

For the strong continuity assertion in §2.5 of Theorem 1 (`theo:main`),
we work directly with a Fourier representative of finite weighted L² norm. The inverse shear
controls the reciprocal weight and hence the negative orders.
`phase_drift_change` transfers the shear to the weight and
`phase_drift_bound` bounds the squared norm uniformly on bounded time intervals.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace BoltzmannBlowup

/-- The inhomogeneous phase weight is strictly positive at every order. -/
theorem phaseWeight_pos (s : ℝ) (p : Vel × Vel) : 0 < phaseWeight s p := by
  unfold phaseWeight
  positivity

/-- Inverse distortion of the weight for arbitrary real order. For negative
order we take reciprocals in the forward estimate at the opposite order. -/
theorem phaseWeight_le_drift_abs (s : ℝ) {t T : ℝ} (ht : |t| ≤ T) (p : Vel × Vel) :
    phaseWeight s p ≤ (2 + 2 * T ^ 2) ^ |s| * phaseWeight s (phaseDrift t p) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact phaseWeight_le_drift hs ht p
  · rw [abs_of_nonpos hs]
    have hneg (q : Vel × Vel) : phaseWeight (-s) q = 1 / phaseWeight s q := by
      unfold phaseWeight
      rw [one_div]
      exact Real.rpow_neg (by positivity) s
    have h := phaseWeight_drift (neg_nonneg.mpr hs) ht p
    rw [hneg, hneg, mul_one_div, div_le_div_iff₀ (phaseWeight_pos s (phaseDrift t p))
      (phaseWeight_pos s p), one_mul] at h
    exact h

/-- Forward distortion of the weight on a bounded interval of times. -/
theorem phaseWeight_drift_abs (s : ℝ) {t T : ℝ} (ht : |t| ≤ T) (p : Vel × Vel) :
    phaseWeight s (phaseDrift t p) ≤ (2 + 2 * T ^ 2) ^ |s| * phaseWeight s p := by
  have h := phaseWeight_le_drift_abs s (t := -t) (T := T)
    (by simpa only [abs_neg] using ht) (phaseDrift t p)
  simpa only [phaseDrift_add, neg_add_cancel, phaseDrift_zero] using h

/-- Changing frequency variables moves transport from the Fourier
representative to the Sobolev weight and reverses time. -/
theorem phase_drift_change (s t : ℝ) (F : Vel × Vel → ℂ) :
    (∫ p, phaseWeight s p * ‖F (phaseDrift t p)‖ ^ 2 ∂volume.prod volume) =
      ∫ p, phaseWeight s (phaseDrift (-t) p) * ‖F p‖ ^ 2 ∂volume.prod volume := by
  rw [← integral_phaseDrift t (fun p => phaseWeight s (phaseDrift (-t) p) * ‖F p‖ ^ 2)]
  simp only [phaseDrift_add, neg_add_cancel, phaseDrift_zero]

/-- Moving only the weight preserves integrability. Division by the
positive weight recovers measurability of the squared modulus. -/
private theorem phase_weight_drift_integrable {s : ℝ} {F : Vel × Vel → ℂ}
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    Integrable (fun p => phaseWeight s (phaseDrift t p) * ‖F p‖ ^ 2)
      (volume.prod volume) := by
  have hm : Measurable (phaseWeight s) := by
    unfold phaseWeight
    fun_prop
  have hq : AEStronglyMeasurable (fun p => ‖F p‖ ^ 2) (volume.prod volume) := by
    refine (hm.inv.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
      (Eventually.of_forall fun p => ?_)
    exact inv_mul_cancel_left₀ (phaseWeight_pos s p).ne' (‖F p‖ ^ 2)
  have hmt := hm.comp (measurePreserving_phaseDrift t).measurable
  have hmq : AEStronglyMeasurable (fun p => phaseWeight s (phaseDrift t p) * ‖F p‖ ^ 2)
      (volume.prod volume) := hmt.aestronglyMeasurable.mul hq
  refine (hi.const_mul ((2 + 2 * |t| ^ 2) ^ |s|)).mono' hmq
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phaseWeight_drift_abs s (t := t) le_rfl p) (sq_nonneg _)

/-- Free transport preserves finite weighted Fourier energy at any order. -/
theorem phase_drift_integrable {s : ℝ} {F : Vel × Vel → ℂ}
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) (t : ℝ) :
    Integrable (fun p => phaseWeight s p * ‖F (phaseDrift t p)‖ ^ 2)
      (volume.prod volume) := by
  have h := (measurePreserving_phaseDrift t).integrable_comp_of_integrable
    (phase_weight_drift_integrable hi (-t))
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, phaseDrift_add, neg_add_cancel, phaseDrift_zero]

/-- Uniform squared H^s norm bound for the free transport group on a
bounded time interval, stated for an arbitrary Fourier representative. -/
theorem phase_drift_bound {s t T : ℝ} {F : Vel × Vel → ℂ} (ht : |t| ≤ T)
    (hi : Integrable (fun p => phaseWeight s p * ‖F p‖ ^ 2) (volume.prod volume)) :
    (∫ p, phaseWeight s p * ‖F (phaseDrift t p)‖ ^ 2 ∂volume.prod volume) ≤
      (2 + 2 * T ^ 2) ^ |s| * (∫ p, phaseWeight s p * ‖F p‖ ^ 2 ∂volume.prod volume) := by
  rw [phase_drift_change]
  have ht' : |(-t)| ≤ T := by simpa only [abs_neg] using ht
  have h := phase_weight_drift_integrable hi (-t)
  refine (integral_mono h (hi.const_mul ((2 + 2 * T ^ 2) ^ |s|)) ?_).trans_eq ?_
  · intro p
    exact (mul_le_mul_of_nonneg_right (phaseWeight_drift_abs s ht' p)
      (sq_nonneg ‖F p‖)).trans_eq (mul_assoc _ _ _)
  · rw [integral_const_mul]

end BoltzmannBlowup
