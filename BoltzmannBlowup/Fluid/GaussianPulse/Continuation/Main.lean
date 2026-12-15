module

public import BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Witnesses

/-!
# A common global selection for the Gaussian construction

Combine Theorem 1 (`th:main`) and Remark 4 in `sec:conclude`.
The result `Selection.global_selection` includes a coupled witness
of the exact data (5.1) and the global limits of all three extensions.
The more specific `Selection.global_selection_with` works with a given
thermal seed and a given sequence of packets.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Parabolic Pulse

/-- The local and global Gaussian solutions on a single diagonal.
The last field keeps the common seed, packets and regular backgrounds
for the very extensions giving the three fluid limits. -/
structure GlobalSelection (e : ℕ → ℝ) (T : ℝ) (u w : Field) (σ : ℕ → ℕ) : Prop where
  /-- The original sequence and its common preparation. -/
  diagonal : Selection e T u w
  /-- Indices for the global fluid limits. -/
  increasing : StrictMono σ
  /-- The two branches and their global continuations. -/
  singular : ∀ b : Bool, ∃ F G h q v A,
    GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
    ∀ n, Realization (e n) T (U T n) (S T n) (accuracy n) (rescaled u n) w b (F n)
  /-- The smooth comparison and its global continuation. -/
  regular : ∃ F G h q v A, GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
    ∀ n, SmoothThrough (e n) T (F n)
  /-- Simultaneous witnesses linking every gas to its exact datum. -/
  witnesses : ∃ ψ P R F G L, GlobalWitnesses e T u w σ ψ P R F G L

variable {e : ℕ → ℝ} {T : ℝ} {u w : Field} {σ : ℕ → ℕ} {ψ : Vel → ℝ}
    {P : Packets} {R : ℕ → ℝ → Gas} {F G : Bool → ℕ → Gas} {L : ℕ → Gas}

/-- Present a coupled choice of solutions in the form of the global
diagonal, with the Gaussian realisations at every scale. -/
theorem GlobalWitnesses.global_selection (h : GlobalWitnesses e T u w σ ψ P R F G L)
    (hs : Selection e T u w) : GlobalSelection e T u w σ := by
  refine ⟨hs,h.increasing,fun b => ?_,?_,ψ,P,R,F,G,L,h⟩
  · obtain ⟨k,q,v,A,hk⟩ := h.singular_limit b
    exact ⟨F b,G b,k,q,v,A,h.singular b,hk,h.realized b⟩
  · obtain ⟨k,q,v,A,hk⟩ := h.regular_limit
    exact ⟨fun n => R n 0,L,k,q,v,A,h.regular,hk,fun n => (h.scale n).regular.2⟩

/-- Keep a prescribed temperature seed and packet sequence even after
global extension and common subsequence extraction. -/
theorem Selection.global_selection_with (hs : Selection e T u w) (hT : 0 < T)
    (hu : NS T u) (hψ : Thermal.Seed ψ) (hS : Slow P) (hP : Tracks T w P)
    (h : ∀ n, ∃ B, AtScale (e n) T u w ψ P n B) :
    ∃ σ R F G L, GlobalSelection e T u w σ ∧ GlobalWitnesses e T u w σ ψ P R F G L := by
  obtain ⟨R,F,hf⟩ := ChosenFamilies.of_scales hψ hS hP h
  obtain ⟨σ,G,L,hg⟩ := hf.global_witnesses hs hT hu
  exact ⟨σ,R,F,G,L,hg.global_selection hs,hg⟩

/-- Remark 4 on the same sequence as the Gaussian construction. -/
theorem Selection.global_selection (hs : Selection e T u w) (hT : 0 < T) (hu : NS T u) :
    ∃ σ, GlobalSelection e T u w σ := by
  obtain ⟨ψ,P,R,F,h⟩ := hs.families
  obtain ⟨σ,_,_,hg⟩ := h.global_witnesses hs hT hu
  exact ⟨σ,hg.global_selection hs⟩

/-- Use the original intervals of the very same families whose global
extensions converge on the common subsequence. -/
theorem GlobalSelection.conclusion (hs : GlobalSelection e T u w σ) :
    FluidConclusion T u w := by
  obtain ⟨_,_,_,_,_,_,h⟩ := hs.witnesses
  exact h.toChosenFamilies.conclusion hs.diagonal (fun b => (h.singular b).prepared)
    h.regular.prepared

/-- Global form of Theorem 1 for the literal Gaussian data. -/
def GlobalConclusion (T : ℝ) (u w : Field) : Prop :=
  ∃ e σ, GlobalSelection e T u w σ

/-- Restrict the global result to the assertions in Theorem 1. -/
theorem GlobalConclusion.fluid (h : GlobalConclusion T u w) : FluidConclusion T u w := by
  obtain ⟨_,_,hs⟩ := h
  exact hs.conclusion

end BoltzmannBlowup.Fluid.GaussianPulse
