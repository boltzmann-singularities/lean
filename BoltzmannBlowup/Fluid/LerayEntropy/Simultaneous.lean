module

public import BoltzmannBlowup.Fluid.LerayEntropy.Preparation
public import BoltzmannBlowup.Fluid.Current.InitialStrong
public import BoltzmannBlowup.Fluid.Current.InitialCurrent
public import BoltzmannBlowup.Fluid.LerayAveraging.Spacetime

/-!
# A common subsequence for the two singular alternatives

In Remark 4 of `sec:conclude`, global continuation and the Leray
limit can be taken for either density behavior. The same Knudsen
numbers and the same subsequence suffice for both. The two weak
flows are not required to be equal after the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open LerayEntropy

open Parabolic

variable {T : ℝ} {e : ℕ → ℝ} {u w : Field}

/-- A common subsequence for the two singular families with global extensions. -/
theorem common_leray_subsequence {F G : Bool → ℕ → Gas} (hT : 0 < T) (hu : NS T u)
    (ha : ∀ b, GlobalFamily e T u (F b) (G b)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ b, ∃ h q v A,
      Convergence (e ∘ σ) (G b ∘ σ) h q ∧ LerayRepresentative (velocity h) v A u T := by
  obtain ⟨σ,hσ,h₀,q₀,v₀,A₀,hc₀,hr₀⟩ := (ha false).leray hT hu
  obtain ⟨_,_,hf⟩ := (ha true).family hT
  obtain ⟨τ,hτ,h₁,q₁,hc₁⟩ := (hf.subseq hσ).compact
  obtain ⟨v₁,A₁,hr₁⟩ := (ha true).leray_subseq hT hu (hσ.comp hτ) hc₁
  refine ⟨σ ∘ τ,hσ.comp hτ,?_⟩
  rintro (_ | _)
  · exact ⟨h₀,q₀,v₀,A₀,hc₀.subseq hτ,hr₀⟩
  · exact ⟨h₁,q₁,v₁,A₁,hc₁,hr₁⟩

/-- Both singular alternatives on the original diagonal extend globally and have
Leray limits on a single subsequence. The full focused data remain available. -/
theorem Diagonal.leray (hd : Diagonal e T u w) (hT : 0 < T) (hu : NS T u) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ b : Bool, ∃ F G h q v A,
      GlobalFamily e T u F G ∧ (∀ n,
        Focused (e n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b (F n)) ∧
      Convergence (e ∘ σ) (G ∘ σ) h q ∧ LerayRepresentative (velocity h) v A u T := by
  choose F G ha hf using hd.global hT hu
  obtain ⟨σ,hσ,hc⟩ := common_leray_subsequence hT hu ha
  refine ⟨σ,hσ,fun b => ?_⟩
  obtain ⟨h,q,v,A,hh,hr⟩ := hc b
  exact ⟨F b,G b,h,q,v,A,ha b,hf b,hh,hr⟩
end BoltzmannBlowup.Fluid
