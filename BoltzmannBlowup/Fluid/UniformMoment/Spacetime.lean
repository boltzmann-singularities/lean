module

public import BoltzmannBlowup.Fluid.UniformMoment.Collision
public import BoltzmannBlowup.Fluid.UniformMoment.Main

/-!
# Uniform space-time integral of the differentiated source

Section 5, `eq:integrated`. The product rule gives joint measurability
on the half-open slab by zero extension. Integrating the phase estimate
then shows that the spatial derivative of the full collision source
retains the weighted phase moment of order 7/4 in time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U B C D K : ℝ} {F G H : Gas}

private theorem joint_extension
    (h : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ)) :
    Joint ((Ico 0 T).indicator F) := by
  classical
  have hc : ContinuousOn (fun _ : ℝ × Phase => (0 : ℝ)) (Ico 0 T ×ˢ univ)ᶜ :=
    continuousOn_const
  have hf := h.measurable_piecewise hc (measurableSet_Ico.prod MeasurableSet.univ)
  unfold Joint
  convert hf using 1
  funext p
  by_cases hp : p.1 ∈ Ico 0 T <;> simp [hp, Set.piecewise]

/-- Measurability of the differentiated source in time and phase,
on the product measure used for its weighted integral. -/
theorem source_measurable (hε : 0 < ε) (h : Classical.Regularity ε T F) (i : Fin 3) :
    AEStronglyMeasurable
      (fun p : ℝ × Phase => Pulse.dx (Classical.source F) i p.1 p.2.1 p.2.2)
      ((volume.restrict (Ico 0 T)).prod (volume.prod volume)) := by
  have hf := joint_extension h.joint.continuousOn
  have hd := joint_extension (F := Pulse.dx F i) (dx_joint h i)
  have he := (hd.collide hf).scale 2
  unfold Joint at he
  refine he.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)]
    with p hp
  rw [dx_source hε h hp, indicator_of_mem hp, indicator_of_mem hp]
  rfl

/-- Integrability over the whole pre-focusing space-time region,
with an explicit common integral bound. -/
theorem Bounds.source_total (h : Bounds ε T U C G H F) (hε : 0 < ε) (hTU : T ≤ U)
    (hB : 0 ≤ B) (hF : Mild.Solution ε T U B F) (hr : Classical.Regularity ε T F)
    (hK : Mild.KernelBounds ε T U K) (i : Fin 3) :
    Integrable (fun p : ℝ × Phase =>
        phaseWeight (7 / 4) (Pulse.dx (Classical.source F) i p.1) p.2)
      ((volume.restrict (Ico 0 T)).prod (volume.prod volume)) ∧
    (∫ p : ℝ × Phase, phaseWeight (7 / 4) (Pulse.dx (Classical.source F) i p.1) p.2
      ∂(volume.restrict (Ico 0 T)).prod (volume.prod volume)) ≤
      4 * ((B * K + 6) * C + C * C) * ∫ t in Ico 0 T, timeWeight T t := by
  have hi := ((Gain.integrableOn_timeWeight T 0 T).mono_set Ico_subset_Icc_self).const_mul
    (4 * ((B * K + 6) * C + C * C))
  rw [← integral_const_mul]
  exact phase_bounds (F := Pulse.dx (Classical.source F) i) (source_measurable hε hr i) hi
    ((ae_restrict_mem measurableSet_Ico).mono fun _ ht => h.source_bound hε hTU hB hF hr hK ht i)

/-- A single coefficient for the time majorant and the total
weighted integral of every differentiated source in the family. -/
theorem uniform_source {G : ℝ → Gas}
    (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 < B) (hD : 0 ≤ D) (hG : RegularFamily ε U G) :
    ∃ C > (0 : ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ parameters ε → 0 < c → 0 ≤ δ → δ ≤ D →
      Pulse.Bounds ε T δ d H → Mild.Perturbation ε T U B c δ d (G a) H F →
      Classical.Regularity ε T F → ∀ i,
      (∀ t ∈ Ico 0 T, Bound (7 / 4) (Pulse.dx (Classical.source F) i t)
        (C * timeWeight T t)) ∧
      Integrable (fun p : ℝ × Phase =>
          phaseWeight (7 / 4) (Pulse.dx (Classical.source F) i p.1) p.2)
        ((volume.restrict (Ico 0 T)).prod (volume.prod volume)) ∧
      (∫ p : ℝ × Phase, phaseWeight (7 / 4) (Pulse.dx (Classical.source F) i p.1) p.2
        ∂(volume.restrict (Ico 0 T)).prod (volume.prod volume)) ≤ C := by
  obtain ⟨A,hA,hf⟩ := uniform hε hT hTU hU hB hD hG
  obtain ⟨K,hK⟩ := Mild.kernel_bounds hε hT.le hU
  let L := 4 * ((B * K + 6) * A + A * A)
  have hk := hK.pos
  have hL : 0 < L := by unfold L; positivity
  let C := max L (L * ∫ t in Ico 0 T, timeWeight T t)
  refine ⟨C,hL.trans_le (le_max_left ..), fun {a c δ d H F} ha hc hδ hu hH hF hr i => ?_⟩
  have h := hf ha hc hδ hu hH hF hr
  obtain ⟨hi,he⟩ := h.source_total hε hTU hB.le hF.toSolution hr hK i
  refine ⟨fun t ht => ?_, hi, he.trans (le_max_right ..)⟩
  exact (h.source_bound hε hTU hB.le hF.toSolution hr hK ht i).widen
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Gain.timeWeight_nonneg _ _))

end BoltzmannBlowup.Fluid.UniformMoment
