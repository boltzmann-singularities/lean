module

public import Boltzmann.Collision.Testing
public import Boltzmann.Data.Povzner.Jump

/-!
# The weak form of the finite angular mass operator

For §5, `eq:mom`, the original gain-minus-loss expression tested by
a bounded observable equals the pair integral of its angular increment.
It suffices to have an integrable incoming pair density. For the bounded
moment tests this follows from integrability of the gas and a uniform
frequency bound, without any a priori moment of the tested order.

Equation (5.1) (`eq:mom`). See `weak_of_integrable_pair` and `weak_bounded`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} {f ψ : Vel → ℝ} {K C : ℝ}

/-- A bounded frequency and a finite mass suffice for absolute integrability
of the pair density, including the collision kernel. -/
theorem integrable_pair_density (ha : Measurable a) (ha0 : ∀ r, 0 ≤ r → 0 ≤ a r)
    (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v) (hfi : Integrable f)
    (hi : ∀ v, Integrable (fun w => a ‖v-w‖ * f w))
    (hK : ∀ v, ∫ w, a ‖v-w‖ * f w ≤ K) :
    Integrable (fun p : Vel × Vel => a ‖p.1-p.2‖ * f p.1 * f p.2) (volume.prod volume) := by
  have hm : Measurable (fun p : Vel × Vel => a ‖p.1-p.2‖ * f p.1 * f p.2) := by fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun v => ?_
    exact ((hi v).const_mul (f v)).congr (ae_of_all _ fun w => by dsimp; ring)
  refine (hfi.mul_const K).mono'
    (hm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  refine ae_of_all _ fun v => ?_
  have he (w : Vel) : ‖a ‖v-w‖ * f v * f w‖ = f v * (a ‖v-w‖ * f w) := by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ha0 _ (norm_nonneg _)) (hf0 v)) (hf0 w))]
    ring
  dsimp only
  rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
  simp_rw [he, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hK v) (hf0 v)

private def pairRate (a : ℝ → ℝ) (f : Vel → ℝ) (e : CollisionEvent) : ℝ :=
  a ‖e.1.1 - e.1.2‖ * f e.1.1 * f e.1.2

private def scatterTest (a : ℝ → ℝ) (f ψ : Vel → ℝ) (e : CollisionEvent) : ℝ :=
  ψ e.1.1 * (a ‖e.1.1 - e.1.2‖ * (f e.2.2 * f e.2.1 - f e.1.2 * f e.1.1))

private theorem integral_scatterTest (ha : Measurable a) (hf : Measurable f)
    (hψ : Measurable ψ) (hC : ∀ v, |ψ v| ≤ C)
    (hi : Integrable (pairRate a f) (eventLaw μ)) :
    (∫ v, ψ v * scatteringIntegral a μ f f v) =
      ∫ e, (pairRate a f e.swap - pairRate a f e) * ψ e.1.1 ∂eventLaw μ := by
  have hm : Measurable (pairRate a f) := by unfold pairRate; fun_prop
  have hu : Measurable (scatterTest a f ψ) := by unfold scatterTest; fun_prop
  have hj := ((preserve_event_swap μ).integrable_comp hm.aestronglyMeasurable).mpr hi
  have he : (fun e : CollisionEvent => (pairRate a f e.swap - pairRate a f e) * ψ e.1.1)
      =ᵐ[eventLaw μ] scatterTest a f ψ := by
    filter_upwards [ae_event_speed μ] with e h
    simp only [pairRate, scatterTest, Prod.swap, h]
    ring
  have ht : Integrable (scatterTest a f ψ) (eventLaw μ) :=
    ((hj.sub hi).mul_bdd (hψ.comp measurable_fst.fst).aestronglyMeasurable (c := C)
      (ae_of_all _ fun e => by rw [Real.norm_eq_abs]; exact hC _)).congr he
  rw [integral_congr_ae he, integral_eventLaw hu ht]
  simp only [scatteringIntegral, scatterTest, event, incoming, integral_const_mul]

/-- Exchange and pair symmetry under integrability of the incoming pair density.
This also applies to angular restrictions of the unbounded hard potential. -/
theorem weak_of_integrable_pair (ha : Measurable a) (hf : Measurable f)
    (hi : Integrable (fun p : Vel × Vel => a ‖p.1-p.2‖ * f p.1 * f p.2) (volume.prod volume))
    (hψ : Continuous ψ) (hC : ∀ v, |ψ v| ≤ C) :
    (∫ v, ψ v * scatteringIntegral a μ f f v) = (1/2 : ℝ) *
      ∫ v, ∫ w, a ‖v-w‖ * f v * f w * Povzner.angularJump μ ψ v w := by
  let P : CollisionEvent → ℝ := fun e => ψ e.1.1
  have hm : Measurable (pairRate a f) := by unfold pairRate; fun_prop
  have hp : Measurable P := hψ.measurable.comp measurable_fst.fst
  have hb : ∀ e, |P e| ≤ C := fun e => hC e.1.1
  have hj : Integrable (pairRate a f) (eventLaw μ) := integrable_incoming_pair
    (F := fun p => a ‖p.1 - p.2‖ * f p.1 * f p.2) (by fun_prop) hi
  have hs : ∀ e, pairRate a f (relabel e) = pairRate a f e := by
    intro e
    simp only [pairRate, relabel, Prod.swap, norm_sub_rev e.1.2 e.1.1]
    ring
  have ht : Measurable (fun e => pairRate a f e * testJump P e) :=
    hm.mul (by unfold testJump; fun_prop)
  rw [integral_scatterTest ha hf hψ.measurable hC hj, integral_exchange_test hm hj hs hp hb,
    integral_eventLaw ht (integrable_testJump hj hp hb)]
  simp only [testJump, P, pairRate, relabel, Prod.swap, event, incoming, Povzner.angularJump,
    Povzner.jump, integral_const_mul]

/-- Weak identity with the full angular pair jump. This applies, in particular,
to each of the bounded moment tests in the proof of `eq:mom`. -/
theorem weak_bounded (ha : Measurable a) (ha0 : ∀ r, 0 ≤ r → 0 ≤ a r)
    (hf : Measurable f) (hf0 : ∀ v, 0 ≤ f v) (hfi : Integrable f)
    (hi : ∀ v, Integrable (fun w => a ‖v-w‖ * f w))
    (hK : ∀ v, ∫ w, a ‖v-w‖ * f w ≤ K) (hψ : Continuous ψ) (hC : ∀ v, |ψ v| ≤ C) :
    (∫ v, ψ v * scatteringIntegral a μ f f v) = (1/2 : ℝ) *
      ∫ v, ∫ w, a ‖v-w‖ * f v * f w * Povzner.angularJump μ ψ v w :=
  weak_of_integrable_pair ha hf (integrable_pair_density ha ha0 hf hf0 hfi hi hK) hψ hC

end Boltzmann
