module

public import BoltzmannBlowup.Fluid.LerayEntropy.Grad

/-!
# Joint scattering measure in reflection variables

For Remark 4 of `sec:conclude`, the angular substitution is valid
jointly in the normal and the partner velocity. It preserves the
integrability condition and the signed collision source.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

/-- The outgoing direction defined by reflection in the normal plane. -/
def outgoing (z : Vel) (ω : Normal) : Normal :=
  ⟨reflect (incomingUnit z) ω.val, by
    rw [mem_sphere,dist_zero_right,reflect_norm,incoming_unit]⟩

/-- Joint measurability of the outgoing direction. -/
theorem outgoing_meas : Measurable (Function.uncurry outgoing) := by
  have hm := incoming_measurable
  unfold Function.uncurry outgoing reflect
  fun_prop

/-- Angular measure preservation, now with values on the unit sphere. -/
theorem outgoing_preserving (z : Vel) :
    MeasurePreserving (outgoing z) (normals (incomingUnit z)) scattering := by
  have hm : Measurable (outgoing z) := outgoing_meas.comp
    (f := fun ω => (z,ω)) (measurable_const.prodMk measurable_id)
  refine ⟨hm,(MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hm]
  exact outgoing_law (incoming_unit _)

/-- Collision change of variables at a given incoming velocity. -/
def transform (v : Vel) (p : CollisionSpace) : CollisionSpace :=
  (p.1,outgoing (v-p.1) p.2)

/-- Reflection normal density on the partner velocity and angular variables. -/
def weight (v : Vel) (p : CollisionSpace) := ENNReal.ofReal (b (v-p.1) p.2)

/-- The measure used in the reflection form of the Maxwell collision term. -/
def reflectedMeasure (v : Vel) : Measure CollisionSpace :=
  (volume.prod area).withDensity (weight v)

/-- Measurability of the collision transformation. -/
theorem transform_meas (v : Vel) : Measurable (transform v) :=
  measurable_fst.prodMk (outgoing_meas.comp (f := fun p : CollisionSpace => (v-p.1,p.2))
    (by fun_prop))

/-- Measurability of the angular density. -/
theorem weight_meas (v : Vel) : Measurable (weight v) :=
  (b_measurable.comp (f := fun p : CollisionSpace => (v-p.1,p.2)) (by fun_prop)).ennreal_ofReal

/-- The normal change of variables pushes the complete collision measure
to the one used in the constant-kernel equation. -/
theorem transform_preserving (v : Vel) :
    MeasurePreserving (transform v) (reflectedMeasure v) collisionMeasure := by
  refine ⟨transform_meas v,Measure.ext_of_lintegral _ fun H hH => ?_⟩
  have hm : Measurable (fun p => H (transform v p)) := hH.comp (transform_meas v)
  have hw := weight_meas v
  rw [lintegral_map hH (transform_meas v),reflectedMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hw hm]
  change _ = ∫⁻ p, H p ∂volume.prod scattering
  rw [lintegral_prod _ (hw.mul hm).aemeasurable,lintegral_prod _ hH.aemeasurable]
  refine lintegral_congr fun w => ?_
  let g (ω : Normal) := H (w,ω)
  have hg : Measurable g := hH.comp (measurable_const.prodMk measurable_id)
  have hl := (outgoing_preserving (v-w)).lintegral_comp hg
  have hi : Measurable (outgoing (v-w)) := (outgoing_preserving _).measurable
  have ha : Measurable (fun ω => ENNReal.ofReal (b (v-w) ω)) :=
    (b_measurable.comp (f := fun ω => (v-w,ω)) (measurable_const.prodMk measurable_id)).ennreal_ofReal
  erw [normals,lintegral_withDensity_eq_lintegral_mul _ ha (hg.comp hi)] at hl
  exact hl

/-- Absolute integrability in scattering variables is equivalent to integrability
against the reflection density. -/
theorem transform_integrable (v : Vel) {f : CollisionSpace → ℝ} (hf : Measurable f) :
    Integrable f collisionMeasure ↔
      Integrable (fun p => b (v-p.1) p.2 * f (transform v p)) (volume.prod area) := by
  rw [← (transform_preserving v).integrable_comp hf.aestronglyMeasurable,
    reflectedMeasure,integrable_withDensity_iff (weight_meas v)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [weight,ENNReal.toReal_ofReal (b_nonneg _ _),Function.comp_apply,
    mul_comm (b _ _)]

/-- Change of variables for the signed collision integral at fixed velocity. -/
theorem transform_integral (v : Vel) {f : CollisionSpace → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂collisionMeasure) =
      ∫ p, b (v-p.1) p.2 * f (transform v p) ∂volume.prod area := by
  rw [← (transform_preserving v).map_eq,
    integral_map_of_stronglyMeasurable (transform_meas v) hf.stronglyMeasurable,
    reflectedMeasure,integral_withDensity_eq_integral_toReal_smul (weight_meas v)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [weight,ENNReal.toReal_ofReal (b_nonneg _ _),smul_eq_mul]

end BoltzmannBlowup.Fluid.Reflection
