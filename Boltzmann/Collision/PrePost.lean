module

public import Boltzmann.Collision.Gain
public import Boltzmann.Data.Transport

/-!
# Collision symmetries for pair observables

For the weak form in §5, `eq:mom`, we retain all four velocities.
At each fixed angle the involution of frames interchanges the two
ordered pairs. Reversing the relative direction and the azimuth
exchanges the labels of the particles. The centre-of-mass change is
adapted from `BoltzmannBlowup/Conservation/Exchange.lean`.

Equation (5.1) (`eq:mom`). See `lintegral_pre_post` and `lintegral_relabel`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set
open scoped ENNReal

/-- An ordered incoming pair and an ordered outgoing pair. -/
abbrev CollisionEvent := (Vel × Vel) × (Vel × Vel)

/-- The four velocities of a collision with prescribed angular variables. -/
def event (p : Vel × Vel) (ρ : ℝ) (ω : Vel) : CollisionEvent :=
  (p, (incoming p.1 ρ p.2 ω).2.2)

/-- Joint measurability of the event. -/
theorem measurable_event :
    Measurable (fun z : (Vel × Vel) × ℝ × Vel => event z.1 z.2.1 z.2.2) := by
  exact measurable_fst.prodMk (measurable_incoming.comp (show Measurable
    (fun z : (Vel × Vel) × ℝ × Vel => (z.1.1, z.2.1, z.1.2, z.2.2)) by fun_prop)).snd.snd

/-- The particle permutation on both ordered pairs. -/
def relabel (z : CollisionEvent) : CollisionEvent := (z.1.swap, z.2.swap)

/-- The permutation is measurable. -/
@[fun_prop] theorem measurable_relabel : Measurable relabel := by
  unfold relabel
  fun_prop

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

private theorem event_centre (c : Vel) (ρ : ℝ) {r : ℝ} (hr : 0 < r)
    {b : Vel × Vel} (hb : b ∈ frames) :
    event (centrePair (c, r • b.1)) ρ b.2 =
      (centrePair (c, r • b.1), centrePair (c, r • (postFrame ρ b).1)) := by
  have hh : (centrePair (c, r • b.1)).1 - (centrePair (c, r • b.1)).2 = r • b.1 := by
    simp [centrePair]
  simp only [event, incoming, hh, NormedSpace.normalize_smul_of_pos hr,
    NormedSpace.normalize_eq_self_of_norm_eq_one hb.1, centrePair_outgoing, norm_smul,
    Real.norm_of_nonneg hr.le, hb.1, mul_one]
  rfl

private theorem event_exchange (c : Vel) (ρ : ℝ) {r : ℝ} (hr : 0 < r)
    {b : Vel × Vel} (hb : b ∈ frames) :
    event (centrePair (c, r • (postFrame ρ b).1)) ρ (postFrame ρ b).2 =
      (event (centrePair (c, r • b.1)) ρ b.2).swap := by
  have hb' : postFrame ρ b ∈ frames := mixFrame_mem (scatter_sq ρ) hb
  have he : (postFrame ρ (postFrame ρ b)).1 = b.1 := scatter_postFrame ρ b
  rw [event_centre _ _ hr hb', event_centre _ _ hr hb, he]
  rfl

variable {F : CollisionEvent → ℝ≥0∞}

private theorem centre_formula (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ p : Vel × Vel, ∫⁻ ω, F (event p ρ ω) ∂azimuth (p.1 - p.2) ∂volume.prod volume) =
      ∫⁻ c : Vel, ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ∫⁻ b, F (event (centrePair (c, r • b.1)) ρ b.2) ∂frameLaw := by
  have hm : Measurable (fun p : Vel × Vel => ∫⁻ ω, F (event p ρ ω) ∂azimuth (p.1 - p.2)) :=
    measurable_lintegral_azimuth (by fun_prop) (F := fun p ω => F (event p ρ ω))
      (hF.comp (measurable_event.comp (show Measurable
        (fun z : (Vel × Vel) × Vel => (z.1, ρ, z.2)) by fun_prop)))
  rw [← centrePair_preserving.lintegral_comp hm, lintegral_prod (fun p => ∫⁻ ω,
    F (event (centrePair p) ρ ω) ∂azimuth ((centrePair p).1 - (centrePair p).2))
    (hm.comp centrePair_preserving.measurable).aemeasurable]
  refine lintegral_congr fun c => ?_
  have hd (r : Vel) : (centrePair (c,r)).1 - (centrePair (c,r)).2 = r := by simp [centrePair]
  simp_rw [hd]
  apply lintegral_polar_frame (F := fun r ω => F (event (centrePair (c, r)) ρ ω))
  exact hF.comp (measurable_event.comp (show Measurable
    (fun p : Vel × Vel => (centrePair (c, p.1), ρ, p.2)) by unfold centrePair; fun_prop))

/-- The pre/post exchange for every fixed half-angle tangent. -/
theorem lintegral_pre_post (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ p : Vel × Vel, ∫⁻ ω, F (event p ρ ω) ∂azimuth (p.1 - p.2) ∂volume.prod volume) =
    ∫⁻ p : Vel × Vel, ∫⁻ ω, F (event p ρ ω).swap ∂azimuth (p.1 - p.2) ∂volume.prod volume := by
  rw [centre_formula hF, centre_formula (F := fun e => F e.swap) (hF.comp measurable_swap)]
  refine lintegral_congr fun c => congrArg (ENNReal.ofReal (4 * Real.pi) * ·) ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => congrArg (ENNReal.ofReal (r ^ 2) * ·) ?_
  have hm : Measurable (fun b : Vel × Vel => F (event (centrePair (c,r • b.1)) ρ b.2)) :=
    hF.comp (measurable_event.comp (show Measurable
      (fun p : Vel × Vel => (centrePair (c, r • p.1), ρ, p.2)) by unfold centrePair; fun_prop))
  rw [← (preserve_postFrame ρ).lintegral_comp hm]
  apply lintegral_congr_ae
  filter_upwards [ae_frameLaw] with b hb
  exact congrArg F (event_exchange c ρ hr hb)

private theorem event_swap (p : Vel × Vel) (ρ : ℝ) (ω : Vel) :
    event p.swap ρ (-ω) = relabel (event p ρ ω) := by
  simp only [event, incoming, relabel, Prod.swap, postV, postW, scatter,
    ← neg_sub p.1 p.2, norm_neg, NormedSpace.normalize_neg, smul_neg]
  exact Prod.ext rfl (Prod.ext (by dsimp; module) (by dsimp; module))

/-- The particle permutation for a fixed half-angle tangent. -/
theorem lintegral_relabel (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ p : Vel × Vel, ∫⁻ ω, F (event p ρ ω) ∂azimuth (p.1 - p.2) ∂volume.prod volume) =
    ∫⁻ p : Vel × Vel, ∫⁻ ω, F (relabel (event p ρ ω)) ∂azimuth (p.1 - p.2)
      ∂volume.prod volume := by
  have hm : Measurable (fun p : Vel × Vel => ∫⁻ ω, F (event p ρ ω) ∂azimuth (p.1 - p.2)) :=
    measurable_lintegral_azimuth (by fun_prop) (F := fun p ω => F (event p ρ ω))
      (hF.comp (measurable_event.comp (show Measurable
        (fun z : (Vel × Vel) × Vel => (z.1, ρ, z.2)) by fun_prop)))
  rw [← Measure.measurePreserving_swap.lintegral_comp hm]
  refine lintegral_congr fun p => ?_
  have he : p.swap.1 - p.swap.2 = -(p.1 - p.2) := (neg_sub p.1 p.2).symm
  rw [he, azimuth_neg, ← (preserve_azimuth_neg (p.1 - p.2)).lintegral_comp
    (show Measurable (fun ω => F (event p.swap ρ ω)) from
      hF.comp (measurable_event.comp (show Measurable
        (fun ω : Vel => (p.swap, ρ, ω)) by fun_prop)))]
  exact lintegral_congr fun ω => congrArg F (event_swap p ρ ω)

end Boltzmann
