module

public import BoltzmannBlowup.Conservation.Source

/-!
# Changes on space-time null sets in the collision operator

For (1.1), `eq:boltzmann`, the exchange of relative directions in §2.3
preserves the measure of velocity pairs. Pull back a full set of space-time
points through each outgoing velocity before taking sections in the
collision variables. This works for arbitrary representatives in the
comparison of Theorem 1 (`theo:main`, §2.4).

Main declarations `scattered_measure_preserving`, `collision_integrands_ae_congr`,
`collision_terms_ae_congr` and `collision_lines_ae_congr`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- In (1.1), `eq:boltzmann`, the map to the outgoing pair sends velocity-pair volume
times the normalised angular law to velocity-pair volume (§2.3). -/
theorem scattered_measure_preserving :
    MeasurePreserving (fun z : Vel × CollisionSpace =>
      (postV z.1 z.2.1 z.2.2.val, postW z.1 z.2.1 z.2.2.val))
      (volume.prod collisionMeasure) (volume.prod volume) := by
  let P (z : (Vel × Vel) × Metric.sphere (0 : Vel) 1) :=
    (postV z.1.1 z.1.2 z.2.val, postW z.1.1 z.1.2 z.2.val)
  have hm : Measurable P := by
    unfold P postV postW
    fun_prop
  have hp : MeasurePreserving P ((volume.prod volume).prod scattering) (volume.prod volume) := by
    refine ⟨hm, ?_⟩
    rw [Measure.ext_iff_lintegral]
    intro F hF
    have hFP : Measurable (fun z => F (P z)) := hF.comp hm
    rw [lintegral_map hF hm, lintegral_prod _ hFP.aemeasurable]
    exact lintegral_collision_exchange hF
  have ha := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  exact hp.comp (MeasurePreserving.symm _ ha)

/-- Keep the time and position fixed in (1.1) and substitute a velocity
map that pulls null sets back to null sets. Taking sections last avoids
any measurability requirement on the predicate. -/
private theorem lift_collision_null {B : Type*} [MeasurableSpace B]
    {μ : Measure ℝ} {ν : Measure B} [SFinite ν] {P : Vel × B → Vel}
    (hP : QuasiMeasurePreserving P (volume.prod ν) volume)
    {p : ℝ × Vel × Vel → Prop} (hp : ∀ᵐ z : ℝ × Vel × Vel ∂μ.prod (volume.prod volume), p z) :
    ∀ᵐ z : ℝ × Vel × Vel ∂μ.prod (volume.prod volume), ∀ᵐ w ∂ν, p (z.1, z.2.1, P (z.2.2, w)) := by
  let ρ := μ.prod (volume : Measure Vel)
  have ht := measurePreserving_prodAssoc μ (volume : Measure Vel) (volume : Measure Vel)
  have ha := measurePreserving_prodAssoc ρ (volume : Measure Vel) ν
  have hQ := (QuasiMeasurePreserving.id ρ).prodMap hP
  have he := (hQ.comp ha.quasiMeasurePreserving).ae (ht.quasiMeasurePreserving.ae hp)
  exact (MeasurePreserving.symm _ ht).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod he)

/-- In (1.1), `eq:boltzmann`, changing the density on a space-time null set preserves
the gain integrand and the partner density almost everywhere. Thus
absolute convergence at almost every point transfers between the
representatives used in §2.4. -/
theorem collision_integrands_ae_congr (k : Kernel) {μ : Measure ℝ} {g h : Gas}
    (ha : ∀ᵐ z : ℝ × Vel × Vel ∂μ.prod (volume.prod volume),
      g z.1 z.2.1 z.2.2 = h z.1 z.2.1 z.2.2) :
    ∀ᵐ z : ℝ × Vel × Vel ∂μ.prod (volume.prod volume),
      (gainTerm k (g z.1 z.2.1) (g z.1 z.2.1) z.2.2 =ᵐ[collisionMeasure]
        gainTerm k (h z.1 z.2.1) (h z.1 z.2.1) z.2.2) ∧
      (g z.1 z.2.1 =ᵐ[volume] h z.1 z.2.1) := by
  have hs := scattered_measure_preserving.quasiMeasurePreserving
  have hv := lift_collision_null hs.fst ha
  have hw := lift_collision_null hs.snd ha
  have hi := lift_collision_null (ν := (volume : Measure Vel)) Measure.quasiMeasurePreserving_snd ha
  filter_upwards [hv, hw, hi] with z hV hW hI
  refine ⟨?_, hI⟩
  filter_upwards [hV, hW] with c h₁ h₂
  exact congrArg (‖z.2.2 - c.1‖ ^ k.γ * ·) (congrArg₂ (· * ·) h₁ h₂)

/-- The gain and full loss of (1.1), `eq:boltzmann`, agree almost everywhere in space-time
for any two almost everywhere equal densities. The time measure is
arbitrary and neither representative needs to be Borel. -/
theorem collision_terms_ae_congr (k : Kernel) {μ : Measure ℝ} {g h : Gas}
    (ha : ∀ᵐ z : ℝ × Vel × Vel ∂μ.prod (volume.prod volume),
      g z.1 z.2.1 z.2.2 = h z.1 z.2.1 z.2.2) :
    ∀ᵐ z : ℝ × Vel × Vel ∂μ.prod (volume.prod volume),
      gain k g g z.1 z.2.1 z.2.2 = gain k h h z.1 z.2.1 z.2.2 ∧
      quadraticLoss k g z.1 z.2.1 z.2.2 = quadraticLoss k h z.1 z.2.1 z.2.2 := by
  filter_upwards [ha, collision_integrands_ae_congr k ha] with z hz hc
  refine ⟨integral_congr_ae hc.1, ?_⟩
  unfold quadraticLoss loss
  rw [hz]
  exact congrArg (h z.1 z.2.1 z.2.2 * ·) (integral_congr_ae
    (hc.2.mono fun w hw => congrArg (‖z.2.2 - w‖ ^ k.γ * ·) hw))

/-- On the slab of Theorem 1 (`theo:main`, §2.4), agreement almost everywhere in space-time
implies agreement of both collision terms of (1.1) for almost every
time on almost every free characteristic. -/
theorem collision_lines_ae_congr (k : Kernel) {g h : Gas} {T : ℝ}
    (ha : ∀ᵐ z : ℝ × Vel × Vel ∂(volume.restrict (Icc 0 T)).prod (volume.prod volume),
      g z.1 z.2.1 z.2.2 = h z.1 z.2.1 z.2.2) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      gain k g g s (z.1 + s • z.2) z.2 = gain k h h s (z.1 + s • z.2) z.2 ∧
      quadraticLoss k g s (z.1 + s • z.2) z.2 = quadraticLoss k h s (z.1 + s • z.2) z.2 := by
  have hc := collision_terms_ae_congr k ha
  have hp := (MeasurePreserving.id (volume.restrict (Icc 0 T))).skew_product
    (μc := (volume : Measure Vel).prod (volume : Measure Vel))
    (μd := (volume : Measure Vel).prod (volume : Measure Vel))
    (g := fun s (z : Vel × Vel) => (z.1 + s • z.2, z.2))
    (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun s => (measurePreserving_flight_shear s).map_eq)
  exact Measure.ae_ae_of_ae_prod
    ((hp.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae hc)

end BoltzmannBlowup
