module

public import BoltzmannBlowup.Fluid.Moments.Collision

/-!
# Joint exchange of the incoming and outgoing pairs

The entropy production in `sec:perturbation` for `th:main` (i) couples the
two pairs in one integrand. To exchange them, draw two independent
directions from the angular probability law, using the first to redefine
the incoming pair and the second for the collision. The first change
preserves phase volume by collision exchange. The second collision depends
only on the common centre and relative speed, so interchanging the two
directions interchanges the roles of the two pairs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open Energy

private abbrev Direction := ↥(Metric.sphere (0 : Vel) 1)
private abbrev Sample := (Vel × Vel) × Direction × Direction
private abbrev samples : Measure Sample :=
  (volume.prod volume).prod (scattering.prod scattering)

private def turn (z : Vel × Vel) (u : Direction) : Vel × Vel :=
  (postV z.1 z.2 u.val, postW z.1 z.2 u.val)

private def test (z : Sample) : Vel × CollisionSpace :=
  ((turn z.1 z.2.1).1, (turn z.1 z.2.1).2, z.2.2)

private def flip (z : Sample) : Sample := (z.1,z.2.2,z.2.1)

private theorem turn_turn (z : Vel × Vel) (u w : Direction) :
    turn (turn z u) w = turn z w := by
  have hs : (turn z u).1 + (turn z u).2 = z.1 + z.2 :=
    collision_momentum _ _ _
  have hr : ‖(turn z u).1 - (turn z u).2‖ = ‖z.1 - z.2‖ := by
    simp only [turn, collision_relative, norm_smul, norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (norm_nonneg _), mul_one]
  change (postV (turn z u).1 (turn z u).2 w.val, postW (turn z u).1 (turn z u).2 w.val) =
    (postV z.1 z.2 w.val, postW z.1 z.2 w.val)
  simp only [postV, postW, hs, hr]

private theorem test_preserving : MeasurePreserving test samples collisionVolume := by
  have hp := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  have ht : MeasurePreserving (fun p : (Vel × Vel) × Direction => turn p.1 p.2)
      ((volume.prod volume).prod scattering) (volume.prod volume) :=
    after_preserving.comp hp
  have he := measurePreserving_prodAssoc ((volume : Measure Vel).prod (volume : Measure Vel))
    scattering scattering
  exact hp.comp ((ht.prod (MeasurePreserving.id scattering)).comp he.symm)

private theorem flip_preserving : MeasurePreserving flip samples samples :=
  (MeasurePreserving.id ((volume : Measure Vel).prod (volume : Measure Vel))).prod
    Measure.measurePreserving_swap

private theorem test_exchange (z : Sample) :
    (beforePair (test z), afterPair (test z)) =
      (afterPair (test (flip z)), beforePair (test (flip z))) := by
  change (turn z.1 z.2.1, turn (turn z.1 z.2.1) z.2.2) =
    (turn (turn z.1 z.2.2) z.2.1, turn z.1 z.2.2)
  rw [turn_turn, turn_turn]

/-- Exchange the full joint law of incoming and outgoing pairs, retaining
integrability as well as the value of the integral. -/
theorem pair_exchange {f : (Vel × Vel) × (Vel × Vel) → ℝ}
    (hm : Measurable f)
    (hi : Integrable (fun p => f (beforePair p, afterPair p)) collisionVolume) :
    Integrable (fun p => f (afterPair p, beforePair p)) collisionVolume ∧
    (∫ p, f (afterPair p, beforePair p) ∂collisionVolume) =
      ∫ p, f (beforePair p, afterPair p) ∂collisionVolume := by
  let g (p) := f (beforePair p, afterPair p)
  let r (p) := f (afterPair p, beforePair p)
  have hg : Measurable g :=
    hm.comp (before_preserving.measurable.prodMk after_preserving.measurable)
  have hr : Measurable r :=
    hm.comp (after_preserving.measurable.prodMk before_preserving.measurable)
  have he : g ∘ test = r ∘ (test ∘ flip) :=
    funext fun z => congrArg f (test_exchange z)
  have hp := test_preserving.comp flip_preserving
  refine ⟨(hp.integrable_comp hr.aestronglyMeasurable).mp ?_, ?_⟩
  · rw [← he]
    exact test_preserving.integrable_comp_of_integrable hi
  · rw [← preserved_integral hp hr, ← preserved_integral test_preserving hg]
    exact integral_congr_ae (ae_of_all _ fun z => (congrFun he z).symm)

end BoltzmannBlowup.Fluid.Moments
