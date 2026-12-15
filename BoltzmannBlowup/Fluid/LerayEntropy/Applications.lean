module

public import BoltzmannBlowup.Fluid.LerayEntropy.GlobalDiagonal
public import BoltzmannBlowup.Fluid.Example.Main
public import BoltzmannBlowup.Fluid.External.Rate
public import BoltzmannBlowup.Fluid.Rough.Main

/-!
# Applications with global limits

The applications of `th:main` retain all three global realizations
of Remark 4 in `sec:conclude`. The same statements apply to the
independent weak profile in Remark 2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open LerayEntropy

variable {T : ℝ} {u w : Field}

/-- Theorem 1 with global continuation and subsequential Leray limits. -/
theorem global_theorem (hT : 0 < T) (hu : NS T u) (hw : Profile T u) :
    GlobalConclusion T u u := global_independent hT hu hw

/-- The global theorem includes all the claims of the original statement. -/
theorem global_statement : FluidStatement :=
  fun _ hT _ hu hw => (global_theorem hT hu hw).fluid

/-- The conditional application using only the stated whole-space fluid input. -/
theorem global_application (h : AlpogeBuckmaster u) :
    GlobalConclusion (1/2) (twice u) (twice u) :=
  global_theorem (by norm_num) h.ns h.profile

/-- Unconditional example with a nonzero self-similar target and zero fluid velocity. -/
theorem global_unconditional (hT : 0 < T) :
    GlobalConclusion T 0 (Example.selfSimilar T Example.swirl) :=
  global_independent hT (Example.ns_zero T) (Example.swirl_profile hT)

/-- Independent rough prescription with a common subsequence for all three
global families. The current and quotient use the given weak gradient. -/
theorem global_rough {dw : Rough.Gradient} (hT : 0 < T)
    (hu : NS T u) (hw : RoughProfile T w dw) :
    ∃ e σ, GlobalDiagonal e T u (Rough.regularise T w) σ ∧
      ∀ b : Bool, ∃ F G h q v A, GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
        ∀ n, RoughMatches (e n) T w dw (F n) ∧ Continued (e n) T (F n) ∧
          if b then RoughBoundedDensity (e n) T w dw (F n) else Concentrates T (F n) := by
  obtain ⟨e,σ,hd⟩ := global_independent hT hu (Rough.regular_profile hT hw)
  refine ⟨e,σ,hd,fun b => ?_⟩
  obtain ⟨F,G,h,q,v,A,ha,hv,hf⟩ := hd.singular b
  refine ⟨F,G,h,q,v,A,ha,hv,fun n => ⟨Rough.transfer_matches hT hw (hf n).matching,
    (hf n).continued,?_⟩⟩
  cases b
  · exact (hf n).behaviour
  · exact Rough.transfer_bounded hT hw (hf n).behaviour

end BoltzmannBlowup.Fluid
