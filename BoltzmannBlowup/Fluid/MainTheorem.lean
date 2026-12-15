module

public import BoltzmannBlowup.Fluid.Main
public import BoltzmannBlowup.Fluid.CompactProfile.Main
public import BoltzmannBlowup.Fluid.WeakNS.Main
public import BoltzmannBlowup.Fluid.Global.SmallEntropy
public import BoltzmannBlowup.Fluid.FocusTrace.Endpoint

/-!
# The fluid theorem and its two applications

Theorem 1 (`th:main`), with the Sobolev version of `eq:NS` and the
compact path formulation of `eq:profile`. The small entropy examples
use the independent prescription of Remark 2, with no external fluid
input. The assertion for the specific viscosity-one solution uses
the whole-space hypothesis stated after Remark 2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {T : ℝ} {u w : Field}

/-- Theorem 1 in the finite-net formulation of the profile condition. -/
theorem fluidStatement_holds : FluidStatement := fluid_theorem

/-- The same fluid velocity occurs in both limits. The momentum and
divergence equations need only hold against compactly supported tests.
The conclusion includes the global extensions and limits of Remark 4. -/
def GlobalStatement : Prop :=
  ∀ T > (0:ℝ), ∀ u : Field, DistributionalFlow 2 T u →
    CompactProfile.H T u (Rough.derivative u) → GlobalConclusion T u u

/-- Full path-space statement, with no pressure or time derivative
specified as part of the fluid data. -/
theorem globalStatement_holds : GlobalStatement := by
  intro T hT u hu hh
  have hn := (distributionalFlow_iff_NS hT).mp hu
  exact global_theorem hT hn ((hn.profile_iff_compact hT).mpr hh)

/-- The conditional whole-space input supplies an actual example with
a common velocity for the two limits and terminal time one half. -/
theorem conditional_example (h : ∃ u, AlpogeBuckmaster u) :
    ∃ u, ClassicalFlow 2 (1/2) u ∧ CompactProfile.H (1/2) u (Rough.derivative u) ∧
      GlobalConclusion (1/2) u u := by
  obtain ⟨u,hu⟩ := h
  exact ⟨twice u,hu.ns.classicalFlow (by norm_num),hu.compact_hypothesis,global_application hu⟩

/-- Singular solutions with arbitrarily small strictly positive entropy.
They may be chosen with the same Knudsen number as the smooth comparison
solution. All three solutions have global continuations. -/
def SmallEntropyExamples (T : ℝ) (w : Field) : Prop :=
  ∀ δ > (0:ℝ), ∃ ε ∈ Ioo (0:ℝ) δ,
    (∀ b : Bool, ∃ F : Gas, Initial F ∧ ClassicalSolution ε T F ∧
      entropy (F 0) ∈ Ioo 0 δ ∧ Heavy F ∧ Matches ε T w F ∧
      (if b then BoundedDensity ε T w F else Concentrates T F) ∧
      FocusTrace.Result T b F ∧ Continued ε T F ∧
      ∃ G : Gas, Renormalized.Global ε 0 G ∧ ∃ U > T, ∀ t ∈ Icc 0 U, G t = F t) ∧
    ∃ F : Gas, Initial F ∧ SmoothThrough ε T F ∧ entropy (F 0) < δ ∧
      ∃ G : Gas, Renormalized.Global ε 0 G ∧ ∃ U > T, ∀ t ∈ Icc 0 U, G t = F t

/-- One sufficiently late index meets all three entropy bounds at once. -/
theorem GlobalConclusion.small_entropy (h : GlobalConclusion T u w) (hT : 0 < T) :
    SmallEntropyExamples T w := by
  intro δ hδ
  obtain ⟨e,σ,hd⟩ := h
  choose F G h q v A hf _hl hs using hd.singular
  obtain ⟨P,Q,_,_,_,_,hp,_,hsm⟩ := hd.regular
  have h₁ : ∀ᶠ n in atTop, ∀ b, entropy (F b n 0) < δ :=
    eventually_all.mpr fun b =>
      ((hf b).prepared.entropy_tendsto (hf b).positive (hf b).small).eventually_lt_const hδ
  have h₂ := (hp.prepared.entropy_tendsto hp.positive hp.small).eventually_lt_const hδ
  obtain ⟨n,he,hs₁,hs₂⟩ := ((hp.small.eventually_lt_const hδ).and (h₁.and h₂)).exists
  refine ⟨e n,⟨hp.positive n,he⟩,fun b => ?_,P n,hp.prepared.initial n,hsm n,hs₂,Q n,
    hp.global_solution n,Parabolic.U T n,Parabolic.U_gt hT n,fun t ht => hp.agreement n t ht.2⟩
  have hx := hs b n
  have h₀ := hx.heavy.entropy_pos hx.initial (hx.trace.entropy_integrable 0 ⟨le_rfl,hT.le⟩)
  exact ⟨F b n,hx.initial,(hf b).prepared.solution n,⟨h₀,hs₁ b⟩,hx.heavy,hx.matching,
    hx.behaviour,hx.origin.toResult,hx.continued,G b n,(hf b).global_solution n,
    Parabolic.U T n,Parabolic.U_gt hT n,fun t ht => (hf b).agreement n t ht.2⟩

/-- No assumption on a singular fluid velocity is required for the
small initial entropy assertion in the abstract. -/
theorem unconditional_small_entropy (hT : 0 < T) :
    SmallEntropyExamples T (Example.selfSimilar T Example.swirl) :=
  (global_unconditional hT).small_entropy hT

end BoltzmannBlowup.Fluid
