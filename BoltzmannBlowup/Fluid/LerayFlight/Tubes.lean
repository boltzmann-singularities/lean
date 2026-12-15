module

public import BoltzmannBlowup.Fluid.LerayFlight.Tests
public import BoltzmannBlowup.Fluid.Renormalized.Normalizers
public import BoltzmannBlowup.Fluid.Renormalized.Dissipation

/-!
# Integrability in moving phase coordinates

For the characteristic formulation in Remark 4 (`sec:conclude`), the
compact sets on which the source is integrated may be transported
by a free flight over any compact interval of times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Renormalized (normalized source slab Normalizer)
local notation "flow" => Renormalized.flight

variable {ε W t b : ℝ} {F : Gas} {Γ γ : ℝ → ℝ}

/-- Free transport in phase at times offset from a fixed time. -/
def tube (ε t : ℝ) (p : ℝ × Phase) := (p.1,flow ε (p.1-t) p.2)

/-- Displacing the phase by free transport at each time preserves volume. -/
theorem tube_preserving (ε t : ℝ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (tube ε t) (μ.prod (volume.prod volume)) (μ.prod (volume.prod volume)) :=
  (MeasurePreserving.id μ).skew_product (g := fun r => flow ε (r-t))
    (by unfold Function.uncurry Renormalized.flight freeX; fun_prop)
    (ae_of_all _ fun s => (preserve ε (s-t)).map_eq)

/-- A compact initial phase set sweeps out a compact tube on a finite
time interval, so the pulled-back source is integrable there. -/
theorem source_tube (h : Renormalized ε 0 W F) (hn : Normalizer Γ γ)
    (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W) {K : Set Phase} (hk : IsCompact K) :
    Integrable (fun p : ℝ × Phase => source γ F p.1 (flow ε (p.1-t) p.2))
      ((volume.restrict (Icc t b)).prod ((volume.prod volume).restrict K)) := by
  let S := Icc t b ×ˢ K
  let V := (fun p : ℝ × Phase => flow ε (p.1-t) p.2) '' S
  have hv : IsCompact V :=
    (isCompact_Icc.prod hk).image (show Continuous
      (fun p : ℝ × Phase => flow ε (p.1-t) p.2) by unfold Renormalized.flight freeX; fun_prop)
  have hi := h.source_integrable Γ γ hn V hv
  rw [Measure.prod_restrict] at hi ⊢
  have hp := (tube_preserving ε t volume).restrict_preimage (s := Icc 0 W ×ˢ V)
    (measurableSet_Icc.prod hv.measurableSet)
  refine (hp.integrable_comp_of_integrable hi).mono_measure
    (Measure.restrict_mono_set _ ?_)
  intro p hP
  exact ⟨Icc_subset_Icc ht.1 hb.2 hP.1,⟨p,hP,rfl⟩⟩

/-- The integrated transported source is locally integrable in the
initial position and velocity. -/
theorem source_local (h : Renormalized ε 0 W F) (hn : Normalizer Γ γ)
    (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W) :
    LocallyIntegrable (fun z : Phase => ∫ r in Icc t b, (ε^2)⁻¹ *
      source γ F r (flow ε (r-t) z)) (volume.prod volume) := by
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  exact ((source_tube h hn ht hb hk).const_mul (ε^2)⁻¹).integral_prod_right

/-- Local phase integrability of the normalised density at a fixed time. -/
theorem normalized_local (h : Renormalized ε 0 W F) (hn : Normalizer Γ γ)
    (hm : Measurable Γ) (ht : t ∈ Icc 0 W) :
    LocallyIntegrable (normalized Γ F t) (volume.prod volume) := by
  obtain ⟨C,hC,hc⟩ := hn.bounded.growth
  have hM : Continuous (fun z : Phase => M z.2) := continuous_M.comp continuous_snd
  have he : Measurable (normalized Γ F t) :=
    hM.measurable.mul (hm.comp ((h.slice_measurable ht).div hM.measurable))
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  have hi := h.phase.integrable t ht K hk
  have hj := hM.continuousOn.integrableOn_compact (μ := volume.prod volume) hk
  refine ((hi.add hj).const_mul C).mono' he.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (h.nonnegative t ht)] with z hz
  exact hc z.2 _ hz

/-- A fixed phase shear preserves local integrability. -/
theorem shift_local {g : Phase → ℝ} (hg : LocallyIntegrable g (volume.prod volume))
    (ε s : ℝ) :
    LocallyIntegrable (fun z => g (flow ε s z)) (volume.prod volume) := by
  refine locallyIntegrable_iff.mpr fun K hk => ?_
  have hi := hk.image (show Continuous (flow ε s) by unfold Renormalized.flight freeX; fun_prop)
  exact (((preserve ε s).restrict_preimage hi.measurableSet).integrable_comp_of_integrable
    (hg.integrableOn_isCompact hi)).mono_measure
      (Measure.restrict_mono_set _ (subset_preimage_image _ _))

end BoltzmannBlowup.Fluid.LerayFlight
