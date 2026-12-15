module

public import BoltzmannBlowup.Moment.Angular
public import BoltzmannBlowup.Conservation.Transport

/-!
# Exchanging relative directions with the half-angle weight

In §2.9, `rem:schwartz`, the partner Gaussian produces the reciprocal
of a chord length in addition to the translated tail in `eq:tail`.
`lintegral_collision_invChord` exchanges the two relative directions
in centre-of-mass coordinates, integrates this angular weight and
returns to a velocity pair. No finiteness is assumed for either side.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- Reciprocal of the chord between the incoming relative direction
and the antipode of σ. Its value at a zero chord is infinite. -/
def invChord (y σ : Vel) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖‖y‖⁻¹ • y + σ‖)⁻¹

private theorem invChord_radial {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : Vel, ∫⁻ σ, F (‖y‖ • σ.val) * invChord y σ.val ∂scattering) ≤
    3 * ∫⁻ y, F y := by
  have hm : Measurable (fun p : Vel × sphere (0 : Vel) 1 =>
      F (‖p.1‖ • p.2.val) * invChord p.1 p.2.val) := by
    exact (hF.comp (by fun_prop)).mul (by unfold invChord; fun_prop)
  have hn : Measurable (fun p : Vel × sphere (0 : Vel) 1 =>
      3 * F (‖p.1‖ • p.2.val)) := measurable_const.mul (hF.comp (by fun_prop))
  rw [← lintegral_const_mul _ hF, ← lintegral_scattering_radial
    (F := fun y => 3 * F y) (measurable_const.mul hF),
    velocity_lintegral_polar (hm.lintegral_prod_right' (ν := scattering)),
    velocity_lintegral_polar (hn.lintegral_prod_right' (ν := scattering))]
  refine lintegral_mono fun r => ?_
  have hr : 0 < r.val := r.property
  have hω (ω : sphere (0 : Vel) 1) : ‖r.val • ω.val‖ = r.val := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
  simp only [invChord, hω, inv_smul_smul₀ hr.ne']
  have hs : Measurable (fun p : sphere (0 : Vel) 1 × sphere (0 : Vel) 1 =>
      F (r.val • p.2.val) * (ENNReal.ofReal ‖p.1.val + p.2.val‖)⁻¹) :=
    (hF.comp (by fun_prop)).mul (by fun_prop)
  rw [lintegral_lintegral_swap hs.aemeasurable, lintegral_const,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_mono fun σ => ?_
  rw [lintegral_const_mul _ (by fun_prop), mul_comm (3 : ℝ≥0∞), mul_assoc]
  exact mul_le_mul_right (lintegral_inv_chord σ) _

/-- Pair of velocities with centre c and difference r. -/
private def momentPair (p : Vel × Vel) : Vel × Vel :=
  (p.1 + (1 / 2 : ℝ) • p.2, p.1 + (1 / 2 : ℝ) • p.2 - p.2)

private theorem momentPair_preserving :
    MeasurePreserving momentPair (volume.prod volume) (volume.prod volume) := by
  have h := (MeasurePreserving.id (volume : Measure Vel)).skew_product
    (μc := (volume : Measure Vel)) (μd := volume) (g := fun v y => v - y)
    (measurable_fst.sub measurable_snd)
    (ae_of_all _ (Measure.map_sub_left_eq_self (volume : Measure Vel)))
  exact h.comp (measurePreserving_flight_shear (1 / 2))

private theorem momentPair_outgoing (c r σ : Vel) :
    (postV (momentPair (c,r)).1 (momentPair (c,r)).2 σ,
      postW (momentPair (c,r)).1 (momentPair (c,r)).2 σ) = momentPair (c, ‖r‖ • σ) := by
  simp only [momentPair, postV, postW, sub_sub_cancel]
  apply Prod.ext <;> dsimp <;> module

private theorem invChord_pair {F : Vel × Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Vel × Vel, ∫⁻ σ,
      F (postV p.1 p.2 σ.val, postW p.1 p.2 σ.val) * invChord (p.1 - p.2) σ.val
        ∂scattering ∂volume.prod volume) ≤ 3 * ∫⁻ p, F p ∂volume.prod volume := by
  let G := fun p : Vel × Vel => ∫⁻ σ,
    F (postV p.1 p.2 σ.val, postW p.1 p.2 σ.val) * invChord (p.1 - p.2) σ.val ∂scattering
  have hg : Measurable (fun p : (Vel × Vel) × sphere (0 : Vel) 1 =>
      F (postV p.1.1 p.1.2 p.2.val, postW p.1.1 p.1.2 p.2.val) *
        invChord (p.1.1 - p.1.2) p.2.val) := by
    exact (hF.comp (by unfold postV postW; fun_prop)).mul (by unfold invChord; fun_prop)
  have hm : Measurable G := hg.lintegral_prod_right'
  change (∫⁻ p, G p ∂volume.prod volume) ≤ _
  rw [← momentPair_preserving.lintegral_comp hm, ← momentPair_preserving.lintegral_comp hF,
    lintegral_prod (fun p => G (momentPair p)) (hm.comp momentPair_preserving.measurable).aemeasurable,
    lintegral_prod (fun p => F (momentPair p)) (hF.comp momentPair_preserving.measurable).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun c => ?_
  have hd (r : Vel) : (momentPair (c,r)).1 - (momentPair (c,r)).2 = r := by
    simp only [momentPair, sub_sub_cancel]
  simp only [G, momentPair_outgoing, hd]
  exact invChord_radial ((hF.comp momentPair_preserving.measurable).comp
    (show Measurable (fun r : Vel => (c,r)) by fun_prop))

/-- Weighted collision exchange for `eq:moment` in §2.9. The two outgoing
velocities can be integrated as an ordinary pair, at a cost of at most
three for the angular factor. -/
theorem lintegral_collision_invChord {F : Vel × Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v : Vel, ∫⁻ z, F (postV v z.1 z.2.val, postW v z.1 z.2.val) *
      invChord (v - z.1) z.2.val ∂collisionMeasure) ≤ 3 * ∫⁻ v, ∫⁻ w, F (v,w) := by
  let H := fun p : (Vel × Vel) × sphere (0 : Vel) 1 =>
    F (postV p.1.1 p.1.2 p.2.val, postW p.1.1 p.1.2 p.2.val) *
      invChord (p.1.1 - p.1.2) p.2.val
  have hm : Measurable H := by
    unfold H
    exact (hF.comp (by unfold postV postW; fun_prop)).mul (by unfold invChord; fun_prop)
  have h := invChord_pair hF
  rw [lintegral_prod _ (hm.lintegral_prod_right' (ν := scattering)).aemeasurable,
    lintegral_prod F hF.aemeasurable] at h
  refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) h
  exact lintegral_prod (fun z : CollisionSpace => H ((v,z.1),z.2))
    (hm.comp (by fun_prop)).aemeasurable

end BoltzmannBlowup
