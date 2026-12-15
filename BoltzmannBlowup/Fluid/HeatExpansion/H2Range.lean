module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Weak
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The graph subspace and its orthogonal complement

For the H² collision estimate in §2 (`sec:regular`, `eq:approx`) we
identify `Represents` with membership in a Hilbert-space closure.
`range_criterion` reduces the converse from weak derivatives to an
orthogonality test against translates of tensor fields.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {f g : Phase → ℝ} {U V : Data}

/-- The ordinary weak derivative equations for all data components, holding
against every compactly supported smooth test on phase space. -/
def WeakData (U : Data) : Prop :=
  ∀ {i : Idx} {l : List Idx} (hl : l ∈ words 2) (hi : i :: l ∈ words 2)
    {φ : Phase → ℝ}, Probe φ →
      (∫ z, U ⟨l,hl⟩ z * slot [i] φ z ∂phaseVolume) =
        -(∫ z, U ⟨i :: l,hi⟩ z * φ z ∂phaseVolume)

/-- Elements of the graph closure satisfy the weak derivative equations. -/
theorem Represents.weakData (hf : Represents f U) : WeakData U :=
  fun {_ _} hl hi {_} hp => hf.weak hl hi hp

/-- The graph map is additive on the core. -/
theorem graph_add (hf : Core f) (hg : Core g) :
    graph (hf.add hg) = graph hf + graph hg := by
  refine PiLp.ext fun i => ?_
  change ((hf.add hg).derivative i.val).mem.toLp _ =
    (hf.derivative i.val).mem.toLp _ + (hg.derivative i.val).mem.toLp _
  rw [← MemLp.toLp_add]
  exact Lp.ext (((graph_ae (hf.add hg) i).trans (EventuallyEq.of_eq (hf.slot_add hg _))).trans
    (((hf.derivative i.val).mem.add (hg.derivative i.val).mem).coeFn_toLp.symm))

/-- The graph map is homogeneous on the core. -/
theorem graph_scale (hf : Core f) (c : ℝ) :
    graph (hf.scale c) = c • graph hf := by
  refine PiLp.ext fun i => ?_
  have he : slot i.val (fun z => c * f z) = c • slot i.val f :=
    funext fun z => congrFun (Expansion.coordinate_scale (hf.spatial z.2).smooth i.val c) z.1
  change ((hf.scale c).derivative i.val).mem.toLp _ =
    c • (hf.derivative i.val).mem.toLp _
  rw [← MemLp.toLp_const_smul]
  exact Lp.ext (((graph_ae (hf.scale c) i).trans (EventuallyEq.of_eq he)).trans
    (((hf.derivative i.val).mem.const_smul c).coeFn_toLp.symm))

/-- The zero function belongs to the tensor core. -/
theorem core_zero : Core (0 : Phase → ℝ) := by
  have hu : Test (0 : Vel → ℝ) := ⟨contDiff_const,HasCompactSupport.zero⟩
  have hv : Mode (0 : Vel → ℝ) :=
    ⟨continuous_const,test_mem hu,0,fun _ => abs_zero.le⟩
  simpa only [Pi.zero_apply,zero_mul,Pi.zero_def] using Core.tensor hu hv

/-- The subspace of graphs before completion. -/
def graphRange : Submodule ℝ Data where
  carrier := {U | ∃ (f : Phase → ℝ) (hf : Core f), graph hf = U}
  zero_mem' := ⟨_,core_zero.sub core_zero,(graph_sub core_zero core_zero).trans (sub_self _)⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,graph_add hf hg⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.scale c,graph_scale hf c⟩

/-- Pairing a core graph with arbitrary data gives ordinary derivative integrals. -/
theorem graph_pairing (hf : Core f) (V : Data) :
    ⟪graph hf,V⟫ = ∑ i : Index, ∫ z, slot i.val f z * V i z ∂phaseVolume := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  exact integral_congr_ae ((graph_ae hf i).mono fun z hz => by simp only [Real.inner_apply,hz])

/-- A Hilbert-space dual criterion for approximation by the tensor core. -/
theorem range_criterion (hm : Measurable f) (he : U base =ᵐ[phaseVolume] f)
    (h : ∀ V ∈ graphRangeᗮ, ⟪U,V⟫ = 0) : Represents f U := by
  have hc : U ∈ closure (graphRange : Set Data) := by
    rw [← Submodule.topologicalClosure_coe,← Submodule.orthogonal_orthogonal_eq_closure]
    exact (Submodule.mem_orthogonal' _ _).mpr h
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hc
  change ∀ n, ∃ (F : Phase → ℝ) (hF : Core F), graph hF = x n at hx
  choose F hF heq using hx
  refine ⟨hm,he,F,hF,?_⟩
  simpa only [heq] using ht

end BoltzmannBlowup.Fluid.H2
