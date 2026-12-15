module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Linear

/-!
# Invariance under linearised collision

The spatial derivative graph is invariant under collision with √M by the
tensor formula and continuity of `linearData`. The resulting bounded linear
map on H² in §2 (`sec:regular`, `eq:approx`) is `X.background`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Core

variable {f g : Phase → ℝ}

private theorem sqrt_mode : Mode sqrtM := by
  obtain ⟨B,_,hb⟩ := sqrtM_bound
  exact ⟨continuous_sqrtM,unit_sqrtM.memLp,B,hb⟩

private theorem linear_tensor (u q : Vel → ℝ) :
    linear (fun z => u z.1 * q z.2) = fun z => u z.1 * Γ sqrtM q z.2 := by
  simpa only [linear,one_mul] using collision_tensor (fun _ => 1) sqrtM u q

private theorem linear_add (hf : Core f) (hg : Core g) :
    linear (f+g) = linear f + linear g := by
  funext z
  simp only [linear,Pi.add_apply,collision,Γ]
  rw [show atX (fun z => sqrtM z.2) z.1 = sqrtM by rfl,← integral_add (sqrt_mode.integrable (hf.velocity z.1) z.2)
    (sqrt_mode.integrable (hg.velocity z.1) z.2)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gammaTerm,QplusTerm,atX,Pi.add_apply]
  ring

/-- The linearised collision preserves the tensor core. -/
theorem background (hf : Core f) : Core (linear f) := by
  induction hf with
  | tensor hu hq =>
    rw [linear_tensor]
    exact tensor hu (sqrt_mode.gamma hq)
  | add hf hg ih₁ ih₂ =>
    rw [linear_add hf hg]
    exact ih₁.add ih₂

/-- Linearised collision commutes with each spatial derivative. -/
theorem slot_background (hf : Core f) (l : List Idx) :
    slot l (linear f) = linear (slot l f) := by
  induction hf with
  | tensor hu hq =>
    rw [linear_tensor,slot_tensor hu,slot_tensor hu,linear_tensor]
  | add hf hg ih₁ ih₂ =>
    rw [linear_add hf hg,hf.background.slot_add hg.background,hf.slot_add hg,
      linear_add (hf.derivative l) (hg.derivative l),ih₁,ih₂]

/-- The ambient operator acts on a classical graph as expected. -/
theorem graph_background (hf : Core f) : linearData (graph hf) = graph hf.background := by
  refine PiLp.ext fun l => Lp.ext ?_
  have he := linearData_ae (hf.derivative l.val).continuous.measurable (graph_ae hf l)
  rw [← hf.slot_background l.val] at he
  exact he.trans (graph_ae hf.background l).symm

end Core

/-- Invariance of the closed graph under the ambient bounded linear operator. -/
theorem linearData_preserves : ∀ U ∈ graphRange.topologicalClosure,
    linearData U ∈ graphRange.topologicalClosure := by
  change graphRange.topologicalClosure ≤ graphRange.topologicalClosure.comap
    linearData.toLinearMap
  refine graphRange.topologicalClosure_minimal ?_
    (graphRange.isClosed_topologicalClosure.preimage linearData.continuous)
  rintro _ ⟨f,hf,rfl⟩
  change linearData (graph hf) ∈ graphRange.topologicalClosure
  rw [hf.graph_background]
  exact (graph_represents hf.background).mem

namespace X

/-- Collision with √M in the first velocity slot. Multiplication by −2
gives 𝓛 in the convention of the manuscript. -/
def background : X →L[ℝ] X := linearData.restrict linearData_preserves

/-- Identification of the linear operator with the velocity collision. -/
theorem background_rep {x : X} {f : Phase → ℝ} (hf : Represents f x.val) :
    Represents (linear f) (background x).val :=
  (rep _).congr hf.square.linear.meas (linearData_ae hf.measurable hf.base_eq)

/-- All weak derivative slots are given by applying the same operator. -/
theorem background_slot (x : X) (l : Index) :
    (background x).val l =ᵐ[phaseVolume] linear (x.val l) :=
  linearPhase_ae _

end X

end BoltzmannBlowup.Fluid.H2
