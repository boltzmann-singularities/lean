module

public import BoltzmannBlowup.Fluid.Capped.Flow
public import BoltzmannBlowup.Fluid.Capped.Moment
public import BoltzmannBlowup.Fluid.Capped.Localisation

/-!
# Global solutions with a cap on the collision frequency

For the approximation in Remark 4 (`sec:conclude`), solve `eq:BE` with
collision term divided by $1 + ρ/n$, for any positive real cap. The
solutions are strictly positive and jointly continuous, with a continuous
derivative along transport lines. Spatial localisation and the second
phase moment are propagated independently.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n A : ℝ} {d : Vel → Vel → ℝ} {F : Gas}

/-- The global Picard limit satisfies every requirement of a capped solution. -/
theorem Approaches.solution (hf : Approaches ε n d F) (h : Setup ε n A d) :
    Solution ε n d F where
  knudsen := h.knudsen
  cap := h.cap
  data := h.data
  initial := hf.initial h
  joint := global_joint fun U _ => (hf.slab h U).joint
  positive := by
    intro t ht x v
    obtain ⟨c,hc,hlo⟩ := hf.lower h t
    exact (mul_pos hc (M_pos _)).trans_le (hlo t ⟨ht,le_rfl⟩ x v)
  upper := fun U _ => ⟨_,(hf.slab h U).pos,fun t ht x => ((hf.slab h U).slice t ht x).upper⟩
  lower := fun U _ => hf.lower h U
  source_joint := global_joint fun U _ => (hf.slab h U).source_joint ε h.cap
  flow := fun _ ht => hf.flow h ht
  mild := fun _ ht => hf.mild h ht
  moment := hf.moment_bound h
  spatial := hf.spatial h

/-- Global positive solution for the density-capped Boltzmann equation. -/
theorem existence {f : Vel → Vel → ℝ} (hε : 0 < ε) (hn : 0 < n) (hf : Data f) :
    ∃ F, Solution ε n f F := by
  obtain ⟨A,hm,hi⟩ := hf.common
  have h : Setup ε n A f := ⟨hε,hn,hf,hm,hi⟩
  obtain ⟨F,hF⟩ := h.converges
  exact ⟨F,hF.solution h⟩

end BoltzmannBlowup.Fluid.Capped
