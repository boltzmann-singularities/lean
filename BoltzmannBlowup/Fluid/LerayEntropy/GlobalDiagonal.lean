module

public import BoltzmannBlowup.Fluid.LerayEntropy.RegularLimit

/-!
# The common global diagonal

Combine `th:main` and Remark 4 of `sec:conclude` on one sequence
of Knudsen numbers. All three solutions admit global extensions
whose physical currents converge locally in L¹ along the same
subsequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open LerayEntropy

open Parabolic

/-- Global continuations of all three families with the same Knudsen
numbers and the same indices for convergence to Leray solutions. -/
structure GlobalDiagonal (e : ℕ → ℝ) (T : ℝ) (u w : Field) (σ : ℕ → ℕ) : Prop where
  /-- Initial construction including positivity and strict decrease of the scales. -/
  diagonal : Diagonal e T u w
  /-- Common subsequence. -/
  increasing : StrictMono σ
  /-- Global singular families with both focusing behaviors. -/
  singular : ∀ b : Bool, ∃ F G h q v A,
    GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
    ∀ n, Focused (e n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b (F n)
  /-- Global family from the smooth comparison solutions. -/
  regular : ∃ F G h q v A, GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
    ∀ n, SmoothThrough (e n) T (F n)

variable {e : ℕ → ℝ} {T : ℝ} {u w : Field} {σ : ℕ → ℕ}

/-- Continuation and compactness for all three families on a given diagonal. -/
theorem Diagonal.global_diagonal (hd : Diagonal e T u w) (hT : 0 < T) (hu : NS T u) :
    ∃ σ, GlobalDiagonal e T u w σ := by
  obtain ⟨σ,hσ,hb⟩ := hd.leray hT hu
  obtain ⟨F,G,ha,hs⟩ := hd.global_smooth hT hu
  obtain ⟨_,_,hg⟩ := ha.family hT
  obtain ⟨τ,hτ,h,q,hc⟩ := (hg.subseq hσ).compact
  have hστ := hσ.comp hτ
  obtain ⟨v,A,hv⟩ := ha.limit hT hu hστ hc
  refine ⟨σ ∘ τ,hd,hστ,fun b => ?_,F,G,h,q,v,A,ha,hv,hs⟩
  obtain ⟨P,H,k,p,y,B,hh,hf,hk,hr⟩ := hb b
  exact ⟨P,H,k,p,y,B,hh,⟨hστ,hk.subseq hτ,hr,hh.current_limit hT hστ (hk.subseq hτ) hr⟩,hf⟩

/-- The original conclusion is realized by the families that extend globally. -/
theorem GlobalDiagonal.conclusion (hd : GlobalDiagonal e T u w σ) :
    FluidConclusion T u w := by
  refine ⟨e,hd.diagonal.positive,hd.diagonal.decreasing,hd.diagonal.limit,fun b => ?_,?_⟩
  · obtain ⟨F,_,_,_,_,_,ha,_,hf⟩ := hd.singular b
    exact ⟨F,ha.prepared,fun n => ⟨(hf n).matching,(hf n).continued,(hf n).behaviour⟩⟩
  · obtain ⟨F,_,_,_,_,_,ha,_,hs⟩ := hd.regular
    exact ⟨F,ha.prepared,hs⟩

/-- Global form of Theorem 1 with an independent prescribed blow-up field. -/
def GlobalConclusion (T : ℝ) (u w : Field) : Prop :=
  ∃ e σ, GlobalDiagonal e T u w σ

/-- The original conclusions follow by retaining the initial intervals. -/
theorem GlobalConclusion.fluid (h : GlobalConclusion T u w) : FluidConclusion T u w := by
  obtain ⟨_,_,hd⟩ := h
  exact hd.conclusion

/-- Independent prescription with global continuation and a global fluid limit. -/
theorem global_independent (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    GlobalConclusion T u w := by
  obtain ⟨e,hd⟩ := exists_diagonal hT hu hw
  exact ⟨e,hd.global_diagonal hT hu⟩

end BoltzmannBlowup.Fluid
