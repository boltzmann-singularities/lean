module

public import Boltzmann.Collision.PrePost
public import Boltzmann.Collision.Measure

/-!
# The measure on collision events

Section 5 uses the two symmetries in the weak formulation. We prove
both as identities of measures for any s-finite angular law, and give
the Fubini formula needed to return to the prescribed integration order.

Equation (1.1) (`eq:boltz`). See `ae_eventLaw` and `ae_event_speed`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

/-- Combine an initial velocity with the partner and angular sample. -/
def collisionMap (z : Vel × CollisionPoint) : CollisionEvent :=
  event (z.1,z.2.1.1) z.2.1.2 (samplePoint z.1 z.2).2

private theorem measurable_collisionMap : Measurable collisionMap := by
  have hw := measurable_tangentDir.comp (show Measurable
    (fun z : Vel × CollisionPoint => (z.1 - z.2.1.1, z.2.2)) by fun_prop)
  exact measurable_event.comp ((measurable_fst.prodMk measurable_snd.fst.fst).prodMk
    (measurable_snd.fst.snd.prodMk hw))

/-- Product of incoming velocities, angular measure and conditional azimuth,
pushed forward to the four velocity variables. -/
def eventLaw (μ : Measure ℝ) : Measure CollisionEvent :=
  (volume.prod ((volume.prod μ).prod ballLaw)).map collisionMap

variable {μ : Measure ℝ} [SFinite μ]

instance : SFinite (eventLaw μ) := by unfold eventLaw; infer_instance

private theorem measurable_at_vel (v : Vel) :
    Measurable (fun p : CollisionPoint => event (v, p.1.1) p.1.2 p.2) :=
  measurable_event.comp (show Measurable
    (fun p : CollisionPoint => ((v, p.1.1), p.1.2, p.2)) by fun_prop)

private theorem lintegral_vel (μ : Measure ℝ) [SFinite μ] {F : CollisionEvent → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ e, F e ∂eventLaw μ) = ∫⁻ v : Vel, ∫⁻ z, F (event (v,z.1.1) z.1.2 z.2)
      ∂angularVolume v μ := by
  rw [eventLaw, lintegral_map hF measurable_collisionMap,
    lintegral_prod (fun z => F (collisionMap z)) (hF.comp measurable_collisionMap).aemeasurable]
  refine lintegral_congr fun v => ?_
  rw [angularVolume, lintegral_map (show Measurable
    (fun z : CollisionPoint => F (event (v,z.1.1) z.1.2 z.2)) from hF.comp (measurable_at_vel v))
    (measurable_samplePoint v)]
  rfl

/-- Tonelli's formula for the prescribed order of integration. -/
theorem lintegral_eventLaw (μ : Measure ℝ) [SFinite μ] {F : CollisionEvent → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ e, F e ∂eventLaw μ) = ∫⁻ v : Vel, ∫⁻ w : Vel, ∫⁻ ρ,
      ∫⁻ ω, F (event (v,w) ρ ω) ∂azimuth (v - w) ∂μ := by
  rw [lintegral_vel μ hF]
  exact lintegral_congr fun v => lintegral_angularVolume _ _
    (F := fun z => F (event (v,z.1.1) z.1.2 z.2)) (hF.comp (measurable_at_vel v))

/-- A second Tonelli formula puts the angular measure first. -/
theorem lintegral_eventLaw_swap (μ : Measure ℝ) [SFinite μ] {F : CollisionEvent → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ e, F e ∂eventLaw μ) = ∫⁻ ρ, ∫⁻ p : Vel × Vel, ∫⁻ ω,
      F (event p ρ ω) ∂azimuth (p.1 - p.2) ∂volume.prod volume ∂μ := by
  rw [lintegral_vel μ hF]
  let G := fun (v : Vel) (ρ : ℝ) (w : Vel) =>
    ∫⁻ ω, F (event (v,w) ρ ω) ∂azimuth (v - w)
  have hm : Measurable (fun z : (Vel × ℝ) × Vel => G z.1.1 z.1.2 z.2) :=
    measurable_lintegral_azimuth (by fun_prop)
      (F := fun (z : (Vel × ℝ) × Vel) ω => F (event (z.1.1,z.2) z.1.2 ω))
      (hF.comp (measurable_event.comp (show Measurable
        (fun p : ((Vel × ℝ) × Vel) × Vel => ((p.1.1.1,p.1.2),p.1.1.2,p.2)) by fun_prop)))
  have he (v : Vel) := lintegral_angularVolume_swap v μ
    (F := fun z => F (event (v,z.1.1) z.1.2 z.2)) (hF.comp (measurable_at_vel v))
  simp_rw [he]
  change (∫⁻ v : Vel, ∫⁻ ρ, ∫⁻ w : Vel, G v ρ w ∂volume ∂μ) = _
  rw [lintegral_lintegral_swap (f := fun v ρ => ∫⁻ w, G v ρ w)
    (hm.lintegral_prod_right' (ν := volume)).aemeasurable]
  refine lintegral_congr fun ρ => Eq.symm ?_
  exact lintegral_prod (fun p : Vel × Vel => G p.1 ρ p.2) (hm.comp (show Measurable
    (fun p : Vel × Vel => ((p.1, ρ), p.2)) by fun_prop)).aemeasurable

/-- Incoming and outgoing pairs have the same role in the event law. -/
theorem preserve_event_swap (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving Prod.swap (eventLaw μ) (eventLaw μ) := by
  refine ⟨measurable_swap, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF measurable_swap, lintegral_eventLaw_swap μ (F := fun e => F e.swap)
    (hF.comp measurable_swap), lintegral_eventLaw_swap μ hF]
  exact lintegral_congr fun ρ => (lintegral_pre_post hF ρ).symm

/-- The measured set of collisions is unchanged under particle exchange. -/
theorem preserve_event_relabel (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving relabel (eventLaw μ) (eventLaw μ) := by
  refine ⟨measurable_relabel, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF measurable_relabel, lintegral_eventLaw_swap μ
    (F := fun e => F (relabel e)) (hF.comp measurable_relabel), lintegral_eventLaw_swap μ hF]
  exact lintegral_congr fun ρ => (lintegral_relabel hF ρ).symm

/-- Fubini in the same order as the original iterated integrals. -/
theorem integral_eventLaw {F : CollisionEvent → ℝ} (hF : Measurable F)
    (hi : Integrable F (eventLaw μ)) :
    (∫ e, F e ∂eventLaw μ) = ∫ v : Vel, ∫ w : Vel, ∫ ρ,
      ∫ ω, F (event (v,w) ρ ω) ∂azimuth (v - w) ∂μ := by
  have hj := hi.comp_measurable measurable_collisionMap
  rw [eventLaw, integral_map measurable_collisionMap.aemeasurable hF.aestronglyMeasurable,
    integral_prod (fun z => F (collisionMap z)) hj]
  apply integral_congr_ae
  filter_upwards [hj.prod_right_ae] with v hv
  have hm : Measurable (fun z : CollisionPoint => F (event (v,z.1.1) z.1.2 z.2)) :=
    hF.comp (measurable_at_vel v)
  have hd : Integrable (fun z : CollisionPoint => F (event (v,z.1.1) z.1.2 z.2))
      (angularVolume v μ) :=
    (integrable_map_measure hm.aestronglyMeasurable (measurable_samplePoint v).aemeasurable).mpr hv
  refine Eq.trans ?_ (integral_angularVolume hm hd)
  exact (integral_map (measurable_samplePoint v).aemeasurable hm.aestronglyMeasurable).symm

/-- Transfer almost sure identities on the conditional circles to the
joint distribution of events. -/
theorem ae_eventLaw {P : CollisionEvent → Prop} (hP : MeasurableSet {e | P e})
    (h : ∀ v w ρ, ∀ᵐ ω ∂azimuth (v - w), P (event (v,w) ρ ω)) :
    ∀ᵐ e ∂eventLaw μ, P e := by
  rw [ae_iff]
  have hs : MeasurableSet {e | ¬ P e} := hP.compl
  rw [← lintegral_indicator_one hs, lintegral_eventLaw μ (measurable_one.indicator hs)]
  have hz (v w : Vel) (ρ : ℝ) :
      (∫⁻ ω, {e | ¬ P e}.indicator (1 : CollisionEvent → ℝ≥0∞) (event (v,w) ρ ω)
        ∂azimuth (v - w)) = 0 := by
    rw [← lintegral_zero (μ := azimuth (v - w))]
    apply lintegral_congr_ae
    filter_upwards [h v w ρ] with ω hω
    exact indicator_of_notMem (by simpa using hω) _
  simp_rw [hz, lintegral_zero]

/-- The relative speed is unchanged at almost every collision event. -/
theorem ae_event_speed (μ : Measure ℝ) [SFinite μ] :
    ∀ᵐ e ∂eventLaw μ, ‖e.2.1 - e.2.2‖ = ‖e.1.1 - e.1.2‖ := by
  apply ae_eventLaw (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  intro v w ρ
  filter_upwards [ae_azimuth (v-w)] with ω hω
  simp only [event, incoming, collision_relative, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  by_cases hvw : v = w
  · simp [hvw]
  rw [norm_scatter (NormedSpace.norm_normalize (sub_ne_zero.mpr hvw)) hω.1
    (by rw [NormedSpace.normalize, real_inner_smul_left, hω.2, mul_zero]) ρ, mul_one]

end Boltzmann
