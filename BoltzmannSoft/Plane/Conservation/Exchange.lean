module

public import BoltzmannSoft.Plane.Conservation.Polar
public import BoltzmannSoft.Plane.Conservation.Transport

/-!
# Centre of mass and relative velocity in §2.2

The angular transformation of (1.1), `eq:be`, preserves the
velocity-pair integral after averaging. The change to centre-of-mass
coordinates is a composition of two measure-preserving transformations.
This extends the argument to the dimension-two remark.

Main declaration `lintegral_collision_exchange`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- Recover the two incoming velocities from their centre and relative velocity. -/
private def centrePair (p : Vel × Vel) : Vel × Vel :=
  (p.1 + (1 / 2 : ℝ) • p.2, p.1 + (1 / 2 : ℝ) • p.2 - p.2)

private theorem centrePair_preserving :
    MeasurePreserving centrePair (volume.prod volume) (volume.prod volume) := by
  have h := (MeasurePreserving.id (volume : Measure Vel)).skew_product
    (μc := (volume : Measure Vel)) (μd := volume) (g := fun v r => v - r)
    (measurable_fst.sub measurable_snd)
    (ae_of_all _ (Measure.map_sub_left_eq_self (volume : Measure Vel)))
  exact h.comp (measurePreserving_flight_shear (1 / 2))

private theorem centrePair_outgoing (c r σ : Vel) :
    (postV (centrePair (c,r)).1 (centrePair (c,r)).2 σ,
      postW (centrePair (c,r)).1 (centrePair (c,r)).2 σ) = centrePair (c, ‖r‖ • σ) := by
  simp only [centrePair, postV, postW, sub_sub_cancel]
  apply Prod.ext <;> dsimp <;> module

/-- Averaging the outgoing velocity pair over scattering directions with the cutoff density
preserves the Lebesgue integral on all pairs. -/
theorem lintegral_collision_exchange (k : Kernel) {F : Vel × Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Vel × Vel, ∫⁻ σ,
      ENNReal.ofReal (angularWeight k (p.1 - p.2) σ) *
        F (postV p.1 p.2 σ.val, postW p.1 p.2 σ.val) ∂scattering ∂volume.prod volume) =
    ∫⁻ p, F p ∂volume.prod volume := by
  let G := fun p : Vel × Vel => ∫⁻ σ,
    ENNReal.ofReal (angularWeight k (p.1 - p.2) σ) *
      F (postV p.1 p.2 σ.val, postW p.1 p.2 σ.val) ∂scattering
  have hg : Measurable (fun p : (Vel × Vel) × sphere (0 : Vel) 1 =>
      ENNReal.ofReal (angularWeight k (p.1.1 - p.1.2) p.2) *
        F (postV p.1.1 p.1.2 p.2.val, postW p.1.1 p.1.2 p.2.val)) := by
    refine Measurable.mul ((measurable_angularWeight k).comp
      (show Measurable (fun p : (Vel × Vel) × Dir => (p.1.1 - p.1.2,p.2)) by
        fun_prop)).ennreal_ofReal (hF.comp ?_)
    unfold postV postW
    fun_prop
  have hm : Measurable G := hg.lintegral_prod_right'
  change (∫⁻ p, G p ∂volume.prod volume) = _
  rw [← centrePair_preserving.lintegral_comp hm, ← centrePair_preserving.lintegral_comp hF,
    lintegral_prod (fun p => G (centrePair p)) (hm.comp centrePair_preserving.measurable).aemeasurable,
    lintegral_prod (fun p => F (centrePair p)) (hF.comp centrePair_preserving.measurable).aemeasurable]
  refine lintegral_congr fun c => ?_
  have hr (u : Vel) : (centrePair (c,u)).1 - (centrePair (c,u)).2 = u := by
    simp [centrePair]
  simp only [G, centrePair_outgoing, hr]
  exact lintegral_scattering_radial k
    ((hF.comp centrePair_preserving.measurable).comp
      (show Measurable (fun r : Vel => (c,r)) by fun_prop))

end BoltzmannSoft.Plane
