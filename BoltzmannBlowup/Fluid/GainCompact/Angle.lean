module

public import BoltzmannBlowup.Fluid.Moments.Exchange
public import BoltzmannBlowup.Fluid.Moments.Difference

/-!
# Angular averaging and the gain in dual form

For Remark 4 after `sec:conclude`, a bounded test on the gain can be
averaged over the outgoing angle. This average is invariant under
collisions. The duality formula is also useful for tests on a full
velocity pair, in particular for computing the square of an average.
The main declarations are `integrable_gain` and `dual`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GainCompact

open Energy

/-- Average of a velocity test over the outgoing angle. -/
def angle (h : Vel → ℝ) (q : Vel × Vel) : ℝ :=
  ∫ σ, h (postV q.1 q.2 σ.val) ∂scattering

variable {h : Vel → ℝ} {A : ℝ}

/-- Averaging a measurable test gives a measurable function of the incoming pair. -/
theorem measurable_angle (hm : Measurable h) : Measurable (angle h) := by
  have hm' : Measurable (fun p : (Vel × Vel) × ↥(Metric.sphere (0 : Vel) 1) =>
      h (postV p.1.1 p.1.2 p.2.val)) := by unfold postV; fun_prop
  exact hm'.stronglyMeasurable.integral_prod_right'.measurable

/-- The angular law has unit mass. -/
theorem angle_bound (hb : ∀ v, |h v| ≤ A) (q : Vel × Vel) : |angle h q| ≤ A := by
  rw [← Real.norm_eq_abs, angle]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun σ => by
    simpa only [Real.norm_eq_abs] using hb (postV q.1 q.2 σ.val)) |>.trans_eq (by simp)

/-- Continuity for bounded continuous tests. -/
theorem continuous_angle (hc : Continuous h) (hb : ∀ v, |h v| ≤ A) : Continuous (angle h) := by
  unfold angle
  refine continuous_of_dominated (bound := fun _ => A) (fun q => ?_)
    (fun q => ae_of_all _ fun σ => ?_) (integrable_const _) (ae_of_all _ fun σ => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold postV
    fun_prop
  · rw [Real.norm_eq_abs]
    exact hb _
  · unfold postV
    fun_prop

/-- Either outgoing velocity gives the same angular average. -/
theorem angle_postW (h : Vel → ℝ) (v w : Vel) :
    angle h (v,w) = ∫ σ, h (postW v w σ.val) ∂scattering := by
  rw [angle, ← measurePreserving_scattering_neg.integral_comp measurableEmbedding_neg]
  simp only [coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg]

/-- The speed of the relative velocity is preserved. -/
theorem relative_norm (p : Vel × CollisionSpace) :
    ‖(afterPair p).1 - (afterPair p).2‖ = ‖p.1 - p.2.1‖ := by
  simp only [afterPair, collision_relative, norm_smul, norm_eq_of_mem_sphere,
    Real.norm_of_nonneg (norm_nonneg _), mul_one]

/-- The angular average depends only on the centre and the relative speed. -/
theorem angle_after (h : Vel → ℝ) (p : Vel × CollisionSpace) :
    angle h (afterPair p) = angle h (beforePair p) := by
  have he : (afterPair p).1 + (afterPair p).2 = p.1 + p.2.1 :=
    collision_momentum _ _ _
  simp only [angle, postV, relative_norm, he, beforePair]

private theorem integral_angle {P : Vel × CollisionSpace → ℝ}
    (hm : Measurable P) (hi : Integrable P collisionVolume) :
    (∫ p, P p ∂collisionVolume) =
      ∫ z, ∫ σ, P (z.1, z.2, σ) ∂scattering ∂(volume.prod volume) := by
  have hp := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  exact (preserved_integral hp hm).symm.trans
    (integral_prod _ (hp.integrable_comp_of_integrable hi))

/-- Exchange incoming and outgoing pairs and average over the free angle. -/
theorem exchange {U : Vel × Vel → ℝ} (hU : Measurable U)
    (hi : Integrable U (volume.prod volume))
    (hm : Measurable h) (hb : ∀ v, |h v| ≤ A) :
    Integrable (fun p => U (afterPair p) * h p.1) collisionVolume ∧
      (∫ p, U (afterPair p) * h p.1 ∂collisionVolume) =
        ∫ q, U q * angle h q ∂volume.prod volume := by
  let T (p : (Vel × Vel) × (Vel × Vel)) := U p.1 * h p.2.1
  have ht : Measurable T := by unfold T; fun_prop
  have hj : Integrable (fun p => T (beforePair p, afterPair p)) collisionVolume :=
    (before_preserving.integrable_comp_of_integrable hi).mul_bdd
      (hm.comp (measurable_fst.comp after_preserving.measurable)).aestronglyMeasurable
      (ae_of_all _ fun p => hb _)
  obtain ⟨hr,he⟩ := Moments.pair_exchange ht hj
  refine ⟨hr, he.trans ?_⟩
  refine (integral_angle (ht.comp
    (before_preserving.measurable.prodMk after_preserving.measurable)) hj).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun q => integral_const_mul (μ := scattering) (U q)
    (fun σ => h (postV q.1 q.2 σ.val))

variable {f g : Vel → ℝ}

/-- Measurability of the gain in the velocity variable. -/
theorem measurable_gain (hf : Measurable f) (hg : Measurable g) : Measurable (Qplus f g) :=
  (Moments.measurable_gain_term (f := fun _ : Vel => f) (g := fun _ : Vel => g)
    (hf.comp measurable_snd) (hg.comp measurable_snd)
    measurable_id).stronglyMeasurable.integral_prod_right'.measurable

/-- Integrability of the gain for signed integrable functions. -/
theorem integrable_gain (hf : Integrable f) (hg : Integrable g) : Integrable (Qplus f g) :=
  (after_preserving.integrable_comp_of_integrable (hf.mul_prod hg)).integral_prod_left

/-- The gain paired with a bounded test. -/
theorem dual (mf : Measurable f) (mg : Measurable g) (hf : Integrable f) (hg : Integrable g)
    (hm : Measurable h) (hb : ∀ v, |h v| ≤ A) :
    (∫ v, Qplus f g v * h v) =
      ∫ q, (f q.1 * g q.2) * angle h q ∂volume.prod volume := by
  have hu : Measurable (fun q : Vel × Vel => f q.1 * g q.2) := (mf.comp measurable_fst).mul (mg.comp measurable_snd)
  obtain ⟨hi, he⟩ := exchange hu (hf.mul_prod hg) hm hb
  rw [← he, integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun v => (integral_mul_const _ _).symm)

end BoltzmannBlowup.Fluid.GainCompact
