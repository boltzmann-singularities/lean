module

public import Boltzmann.Collision.Event

/-!
# Testing by one-particle observables

The pair symmetries give the factor one half in `eq:mom`. This
calculation first takes place on the event measure. The application
to velocity densities is in `Collision.Weak`.

Equation (5.1) (`eq:mom`). See `integral_exchange_test` and `integrable_testJump`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter
open scoped ENNReal

variable {μ : Measure ℝ}

/-- A function of the incoming pair alone is integrable on collision events
when the angular mass and the pair integral are finite. -/
theorem integrable_incoming_pair [IsFiniteMeasure μ] {F : Vel × Vel → ℝ}
    (hF : Measurable F) (hi : Integrable F (volume.prod volume)) :
    Integrable (fun e : CollisionEvent => F e.1) (eventLaw μ) := by
  refine ⟨(hF.comp measurable_fst).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_eventLaw_swap μ
    (F := fun e => ENNReal.ofReal ‖F e.1‖) (hF.norm.ennreal_ofReal.comp measurable_fst)]
  simp only [event, lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_norm F).mp hi.hasFiniteIntegral)
    (measure_lt_top _ _)

variable [SFinite μ]

omit [SFinite μ] in
private theorem integral_preserved {τ : CollisionEvent → CollisionEvent}
    (hτ : MeasurePreserving τ (eventLaw μ) (eventLaw μ))
    {F : CollisionEvent → ℝ} (hF : Measurable F) :
    (∫ e, F (τ e) ∂eventLaw μ) = ∫ e, F e ∂eventLaw μ := by
  rw [← integral_map hτ.measurable.aemeasurable hF.aestronglyMeasurable, hτ.map_eq]

/-- The pair increment on an event, expressed using a function of the
event (typically a test evaluated at its first incoming velocity). -/
def testJump (P : CollisionEvent → ℝ) (e : CollisionEvent) : ℝ :=
  P e.swap + P (relabel e).swap - (P e + P (relabel e))

/-- Microreversibility in the integrated weak form. Here `A` includes the
radial coefficient, which is invariant under the pre/post exchange. -/
theorem integral_exchange_test {A P : CollisionEvent → ℝ} {C : ℝ}
    (hA : Measurable A) (hi : Integrable A (eventLaw μ)) (hs : ∀ e, A (relabel e) = A e)
    (hP : Measurable P) (hC : ∀ e, |P e| ≤ C) :
    (∫ e, (A e.swap - A e) * P e ∂eventLaw μ) =
    (1 / 2 : ℝ) * ∫ e, A e * testJump P e ∂eventLaw μ := by
  have hswap := preserve_event_swap μ
  have hrel := preserve_event_relabel μ
  have hm (τ : CollisionEvent → CollisionEvent) (hτ : Measurable τ) :
      Integrable (fun e => A e * P (τ e)) (eventLaw μ) :=
    hi.mul_bdd (hP.comp hτ).aestronglyMeasurable
      (ae_of_all _ fun e => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC (τ e))
  have hp : ∀ᵐ e ∂eventLaw μ, ‖P e‖ ≤ C :=
    ae_of_all _ fun e => by rw [Real.norm_eq_abs]; exact hC e
  have hq : Integrable (fun e => A e.swap * P e) (eventLaw μ) :=
    ((hswap.integrable_comp hA.aestronglyMeasurable).mpr hi).mul_bdd hP.aestronglyMeasurable hp
  have h₁ : (∫ e, A e.swap * P e ∂eventLaw μ) =
      ∫ e, A e * P e.swap ∂eventLaw μ :=
    integral_preserved hswap (F := fun e => A e * P e.swap) (hA.mul (hP.comp measurable_swap))
  have h₂ (τ : CollisionEvent → CollisionEvent) (hτ : Measurable τ) :
      (∫ e, A e * P (τ (relabel e)) ∂eventLaw μ) = ∫ e, A e * P (τ e) ∂eventLaw μ := by
    simpa only [hs] using integral_preserved hrel (F := fun e => A e * P (τ e))
      (hA.mul (hP.comp hτ))
  have hh := h₂ id measurable_id
  have h₃ := h₂ Prod.swap measurable_swap
  simp only [id_eq] at hh
  have h₀ : Integrable (fun e => A e * P e) (eventLaw μ) := hi.mul_bdd hP.aestronglyMeasurable hp
  have h₁' := hm Prod.swap measurable_swap
  have h₂' := hm relabel measurable_relabel
  have h₃' := hm (fun e => (relabel e).swap) (measurable_swap.comp measurable_relabel)
  simp only [sub_mul, testJump, mul_sub, mul_add]
  have hplus : Integrable (fun e => A e * P e.swap + A e * P (relabel e).swap)
      (eventLaw μ) := h₁'.add h₃'
  have hminus : Integrable (fun e => A e * P e + A e * P (relabel e)) (eventLaw μ) :=
    h₀.add h₂'
  rw [integral_sub hq h₀, integral_sub hplus hminus, integral_add h₁' h₃',
    integral_add h₀ h₂', h₁, hh, h₃]
  ring

omit [SFinite μ] in
/-- Integrability of the weak form for bounded tests. -/
theorem integrable_testJump {A P : CollisionEvent → ℝ} {C : ℝ}
    (hi : Integrable A (eventLaw μ)) (hP : Measurable P) (hC : ∀ e, |P e| ≤ C) :
    Integrable (fun e => A e * testJump P e) (eventLaw μ) := by
  refine hi.mul_bdd (show Measurable (testJump P) by unfold testJump; fun_prop).aestronglyMeasurable
    (c := 4 * C) (ae_of_all _ fun e => ?_)
  rw [Real.norm_eq_abs, testJump]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith [hC e.swap, hC (relabel e).swap, hC e, hC (relabel e)]

end Boltzmann
