module

public import BoltzmannBlowup.Comparison.RepresentativeLines
public import Mathlib.Tactic.Module

/-!
# Collision integrals are unchanged by exceptional free lines

For the competitor in Theorem 1 (`theo:main`, §2.4), equality along
almost all characteristics must be transferred through both outgoing
velocity maps. At fixed time, relative velocity and scattering direction,
each of these maps translates the initial phase coordinates. Fubini and
invariance under translation suffice for `AgreeOnLines.collision_terms`.
No pointwise statement about exceptional velocity slices is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannBlowup

variable {k : Kernel} {d T : ℝ} {f g : Gas}

private theorem AgreeOnLines.translate (h : AgreeOnLines T f g)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {u : X → Vel} (hu : Measurable u) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂μ,
      f t (z.1 + t • z.2) (z.2 + u x) = g t (z.1 + t • z.2) (z.2 + u x) := by
  obtain ⟨A,hA,hmA,h'⟩ := h.exists_measurable_mem
  let B := fun q : ℝ × X => ((-q.1) • u q.2,u q.2)
  have hB : Measurable B := by unfold B; fun_prop
  have ha : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      ∀ᵐ q ∂(volume.restrict (Icc 0 T)).prod μ, z + B q ∈ A := by
    refine (Measure.ae_ae_comm (hmA.preimage
      (measurable_fst.add (hB.comp measurable_snd)))).mpr ?_
    refine Eventually.of_forall fun q => ?_
    exact (measurePreserving_add_right (volume.prod volume) (B q)).quasiMeasurePreserving.ae hA
  filter_upwards [ha] with z hz
  filter_upwards [Measure.ae_ae_of_ae_prod hz, ae_restrict_mem measurableSet_Icc] with t ht ht'
  filter_upwards [ht] with x hx
  have he := h' _ hx t ht'
  simp only [B, Prod.fst_add, Prod.snd_add] at he
  rwa [show z.1 + (-t) • u x + t • (z.2 + u x) = z.1 + t • z.2 by module] at he

private theorem translate_postV (v w σ : Vel) : v + postV 0 (w - v) σ = postV v w σ := by
  unfold postV
  rw [show (0 : Vel) - (w - v) = v - w by module]
  module

private theorem translate_postW (v w σ : Vel) : v + postW 0 (w - v) σ = postW v w σ := by
  unfold postW
  rw [show (0 : Vel) - (w - v) = v - w by module]
  module

/-- On almost every line at almost every time, the gain integrands
agree almost everywhere in the collision variables and the partner
densities agree almost everywhere in velocity. -/
theorem AgreeOnLines.collision_terms (h : AgreeOnLines T f g) (k : Kernel) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (gainTerm k (f t (z.1 + t • z.2)) (f t (z.1 + t • z.2)) z.2 =ᵐ[collisionMeasure]
        gainTerm k (g t (z.1 + t • z.2)) (g t (z.1 + t • z.2)) z.2) ∧
      (f t (z.1 + t • z.2) =ᵐ[volume] g t (z.1 + t • z.2)) := by
  have hV := h.translate collisionMeasure
    (show Measurable (fun p : CollisionSpace => postV 0 p.1 p.2.val) by unfold postV; fun_prop)
  have hW := h.translate collisionMeasure
    (show Measurable (fun p : CollisionSpace => postW 0 p.1 p.2.val) by unfold postW; fun_prop)
  have hi := h.translate (volume : Measure Vel) measurable_id
  filter_upwards [hV,hW,hi] with z hzV hzW hzi
  filter_upwards [hzV,hzW,hzi] with t htv htw hti
  have hp : MeasurePreserving (fun p : CollisionSpace => (p.1 - z.2,p.2))
      collisionMeasure collisionMeasure :=
    (measurePreserving_sub_right volume z.2).prod (MeasurePreserving.id scattering)
  constructor
  · filter_upwards [hp.quasiMeasurePreserving.ae htv, hp.quasiMeasurePreserving.ae htw]
      with p hv hw
    simp only [translate_postV, translate_postW] at hv hw
    rw [gainTerm, gainTerm, hv, hw]
  · filter_upwards [(measurePreserving_sub_right volume z.2).quasiMeasurePreserving.ae hti]
      with w hw
    simpa only [id_eq, show z.2 + (w - z.2) = w by module] using hw

end BoltzmannBlowup
