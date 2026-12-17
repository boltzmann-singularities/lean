module

public import Boltzmann.Data.SchwartzJets

/-!
# The transport drift preserves phase decay

In §6 the evolution equation `eq:boltz` (1.1) gives rapid phase decay of time
derivatives by induction. This file handles the linear term and finite sums. The
product rule costs at most one velocity bracket for every phase derivative of the
drift.

The results include `SchwartzJets.sum`, `SchwartzJets.sub` and
`SchwartzJets.drift`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.SchwartzJets
open Set Fast

variable {f g : Gas}

/-- Sums preserve uniform phase decay. -/
theorem add (hf : SchwartzJets f) (hg : SchwartzJets g) : SchwartzJets (f + g) :=
  ⟨hf.toJets.add hg.toJets, fun I => ((hf.decay I).add (hg.decay I)).congr
    fun t ht => (chain_add (hf.smooth t ht) (hg.smooth t ht) I).symm⟩

/-- Off-slab extensions are immaterial. -/
theorem congr (hf : SchwartzJets f) (he : ∀ t ∈ Icc (0 : ℝ) 2, f t = g t) :
    SchwartzJets g :=
  ⟨hf.toJets.congr he, fun I => (hf.decay I).congr fun t ht => chain_congr (he t ht) I⟩

/-- Multipliers for which every phase derivative costs at most one velocity bracket. -/
private def LinearGrowth (g : Gas) : Prop :=
  ∀ I, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖chain I g t x v‖ ≤ B * bracket v

private theorem mul_linear (hf : SchwartzJets f) (hg : Jets (Icc 0 2) g) (hb : LinearGrowth g) :
    SchwartzJets (g * f) := by
  refine ⟨hg.mul hf.toJets, fun I => ?_⟩
  induction I generalizing f g with
  | nil =>
    obtain ⟨B, hB, h⟩ := hb []
    exact (hf.decay []).mul hB h
  | cons i I ih =>
    exact ((ih hf (hg.axis i) (fun J => hb (i :: J))).add (ih (hf.axis i) hg hb)).congr
      fun t ht => (chain_mul_cons (hg.smooth t ht) (hf.smooth t ht) i I).symm

private theorem constant_growth (c : ℝ) : LinearGrowth (Fast.constGas c) := by
  intro I
  obtain ⟨d, he⟩ := chain_constant I c
  rw [he]
  exact ⟨‖d‖, norm_nonneg d, fun _ _ _ v =>
    le_mul_of_one_le_right (norm_nonneg d) (one_le_bracket v)⟩

/-- Scalar multiplication preserves rapid decay. -/
theorem smul (hf : SchwartzJets f) (c : ℝ) : SchwartzJets (c • f) :=
  mul_linear hf (jetDecay_constant (Icc 0 2) le_rfl c).toJets (constant_growth c)

/-- Subtraction preserves rapid decay. -/
theorem sub (hf : SchwartzJets f) (hg : SchwartzJets g) : SchwartzJets (f - g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- The zero profile and its derivatives vanish everywhere. -/
theorem zero : SchwartzJets 0 := by
  refine ⟨(jetDecay_constant (Icc 0 2) le_rfl 0).toJets, fun I m q _ => ?_⟩
  have hz : chain I 0 = 0 := by
    induction I using List.reverseRecOn with
    | nil => rfl
    | append_singleton I i ih =>
      rw [chain_last, ih]
      exact axis_constant i 0
  rw [hz]
  exact ⟨0, le_rfl, by simp⟩

/-- The finite sums in the differentiated equation preserve rapid decay. -/
theorem sum {ι : Type*} {A : Finset ι} {F : ι → Gas}
    (h : ∀ i ∈ A, SchwartzJets (F i)) : SchwartzJets (∑ i ∈ A, F i) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i A)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The one-power velocity loss from the transport drift can be absorbed
at all phase orders, uniformly on the closed slab. -/
theorem drift (hf : SchwartzJets f) : SchwartzJets (Fast.drift f) := by
  rw [drift_sum]
  refine sum (fun i _ => mul_linear (hf.axis (.inl i)) (jetDecay_velocity _ i).toJets ?_)
  intro I
  cases I with
  | nil =>
    refine ⟨1, zero_le_one, fun _ _ _ v => ?_⟩
    rw [one_mul]
    exact (PiLp.norm_apply_le v i).trans (norm_le_bracket v)
  | cons j I =>
    rw [chain_cons, axis_velocity]
    exact constant_growth _ I

end Boltzmann.SchwartzJets
