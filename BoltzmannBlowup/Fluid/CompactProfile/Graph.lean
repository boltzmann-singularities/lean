module

public import BoltzmannBlowup.Fluid.CompactProfile.Pair

/-!
# The closed graph of the weak gradient

For hypothesis (H), `eq:profile`, we identify X with the closed
subspace of the Lᵖ product cut out by the distributional derivative
identities. The inherited norm is the sum norm. Completeness holds
for the graph itself, so every path limit retains its weak gradient.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- Scalar functions testing the weak gradient. -/
abbrev Probe := {φ : Vel → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

/-- Coordinate derivative of a test function. -/
def partialTest (i : Idx) (φ : Probe) (x : Vel) := fderiv ℝ φ.val x (axis i)

/-- A test derivative is continuous. -/
theorem partialTest_continuous (i : Idx) (φ : Probe) : Continuous (partialTest i φ) :=
  (φ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A test derivative is compactly supported. -/
theorem partialTest_compact (i : Idx) (φ : Probe) : HasCompactSupport (partialTest i φ) :=
  φ.property.2.fderiv_apply ℝ (axis i)

/-- Linear discrepancy in the distributional derivative identity. -/
def residual (i : Idx) (φ : Probe) : Ambient →L[ℝ] Vel :=
  (test 2 φ.property.1.continuous φ.property.2).comp
    ((PiLp.proj 1 _ i).comp (WithLp.sndL 1 ℝ _ _)) +
  (test 6 (partialTest_continuous i φ) (partialTest_compact i φ)).comp (WithLp.fstL 1 ℝ _ _)

/-- The weak derivative graph in the normed product. -/
def graph : Submodule ℝ Ambient :=
  ⨅ i : Idx, ⨅ φ : Probe, LinearMap.ker (residual i φ).toLinearMap

/-- All derivative constraints are closed in the strong product topology. -/
theorem graph_closed : IsClosed (graph : Set Ambient) := by
  simp only [graph,Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun φ => (residual i φ).isClosed_ker

/-- The Banach space used for paths in hypothesis (H). -/
abbrev X := ↥graph

/-- Completeness of the graph with the inherited sum norm. -/
instance completeX : CompleteSpace X := completeSpace_coe_iff_isComplete.mpr graph_closed.isComplete

/-- Evaluating a discrepancy on representatives gives the standard
pair of weak integrals. -/
theorem residual_pair (A : Data) (ha : FiniteX A) (i : Idx) (φ : Probe) :
    residual i φ (pair A ha) = (∫ x, φ.val x • A.2 i x) +
      ∫ x, fderiv ℝ φ.val x (axis i) • A.1 x := by
  change test 2 φ.property.1.continuous φ.property.2 ((ha.column i).toLp (A.2 i)) +
    test 6 (partialTest_continuous i φ) (partialTest_compact i φ) (ha.value.toLp A.1) = _
  rw [test_pair,test_pair]
  rfl

/-- Membership in the closed graph means exactly that the prescribed
columns are the weak gradients of the velocity. -/
theorem mem_graph (A : Data) (ha : FiniteX A) : pair A ha ∈ graph ↔ Weak A := by
  simp only [graph,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,residual_pair]
  constructor
  · intro h i φ hs hc
    let ψ : Probe := ⟨φ,hs,hc⟩
    exact ⟨product_integrable hs.continuous hc (ha.column i),
      product_integrable (partialTest_continuous i ψ) (partialTest_compact i ψ) ha.value,
      eq_neg_of_add_eq_zero_left (h i ψ)⟩
  · intro h i φ
    exact eq_neg_iff_add_eq_zero.mp (h i φ.val φ.property.1 φ.property.2).2.2

/-- Passage from weakly differentiable representatives to X. -/
def ofWeak (A : Data) (ha : FiniteX A) (hw : Weak A) : X := ⟨pair A ha,(mem_graph _ ha).mpr hw⟩

end BoltzmannBlowup.Fluid.CompactProfile
