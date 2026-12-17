module

public import Boltzmann.Limit.Equicontinuity
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# The simultaneous subsequence in §5

We use Arzelà–Ascoli with the compact-open topology on the entire closed
slab. Taking a countable product of compact closures before sequential
extraction gives one subsequence for all phase orders and all compact
subsets of spacetime.

Section 5 (`sec:limit`). See `PhaseBounds.tensor_subsequence`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology

private theorem tensor_finite (j : ℕ) : FiniteDimensional ℝ (PhaseTensor j) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).symm.toLinearEquiv.finiteDimensional
  | succ i ih =>
    let e : PhaseTensor (i + 1) ≃ₗᵢ[ℝ] ((Vel × Vel) →L[ℝ] PhaseTensor i) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ => Vel × Vel) ℝ
    exact LinearEquiv.finiteDimensional (V := (Vel × Vel) →L[ℝ] PhaseTensor i)
      e.symm.toLinearEquiv

private theorem compact_closure_of_equi {X Y : Type} [TopologicalSpace X]
    [LocallyCompactSpace X] [MetricSpace Y] [CompleteSpace Y] {G : ℕ → C(X, Y)}
    (he : Equicontinuous (fun n => ⇑(G n)))
    (hc : ∀ x, ∃ Q, IsCompact Q ∧ ∀ n, G n x ∈ Q) : IsCompact (closure (range G)) := by
  have : T2Space (UniformOnFun X Y {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering <| eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(X, Y) => ⇑f) (𝔖 := {K : Set X | IsCompact K}) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · intro K _
    let u : range G → ℕ := fun f => f.2.choose
    have hu : (fun n => ⇑(G n)) ∘ u = (fun f : C(X, Y) => ⇑f) ∘
        (Subtype.val : range G → C(X, Y)) := by
      funext f
      exact congrArg DFunLike.coe f.2.choose_spec
    rw [← hu]
    exact (he.comp u).equicontinuousOn K
  · intro K _ x _
    obtain ⟨Q, hQ, hG⟩ := hc x
    refine ⟨Q, hQ, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hG n

variable {F : ℕ → Gas}

/-- A subsequence for which every phase derivative converges locally uniformly
to a continuous tensor on the closed slab. -/
theorem PhaseBounds.tensor_subsequence (h : PhaseBounds F) (hT : PhaseIncrements F) :
    ∃ (φ : ℕ → ℕ) (G : ∀ j : ℕ, SlabPoint → PhaseTensor j),
      StrictMono φ ∧ ∀ j, Continuous (G j) ∧
        TendstoLocallyUniformly (fun n => phaseOnSlab j (F (φ n))) (G j) atTop := by
  have : LocallyCompactSpace SlabPoint :=
    (isClosed_Icc.prod isClosed_univ).locallyCompactSpace
  let L (n j : ℕ) : C(SlabPoint, PhaseTensor j) :=
    ⟨phaseOnSlab j (F n), (h.equicontinuous hT j).continuous n⟩
  let K (j : ℕ) := closure (range (fun n => L n j))
  have hK (j : ℕ) : IsCompact (K j) := by
    have := tensor_finite j
    have := FiniteDimensional.proper_real (PhaseTensor j)
    apply compact_closure_of_equi (G := fun n => L n j) (h.equicontinuous hT j)
    obtain ⟨B, hB⟩ := h.bound j
    intro z
    refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB n z.1.1 z.2.1 z.1.2.1 z.1.2.2
  obtain ⟨G, _, φ, hφ, hG⟩ := (isCompact_pi_infinite hK).tendsto_subseq
    (x := L) (fun n j => subset_closure (mem_range_self n))
  refine ⟨φ, fun j => ⇑(G j), hφ, ?_⟩
  intro j
  exact ⟨(G j).continuous, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (tendsto_pi_nhds.mp hG j)⟩

end Boltzmann
