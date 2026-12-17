module

public import Boltzmann.Fast.Joint

/-!
# Partial derivatives of smooth profiles on a closed slab

For the smooth approximants of §6, the joint smoothness assertion alone
gives phase regularity at all orders. The full Fréchet derivative is taken
within the slab. Its phase components are ordinary partial derivatives,
and its time component is the one-sided derivative at either endpoint.

Section 5 (`sec:limit`). See `Fast.smoothOn_slabD` and `Fast.phaseRegular_of_smoothOn`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter
open scoped ContDiff

variable {a b : ℝ} {f : Gas}

/-- On a closed slab a purely spatial or velocity direction is unrestricted,
including on the two boundary slices. -/
theorem smoothOn_axis (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (jointGas f) (Icc a b ×ˢ univ)) (i : PhaseIndex) :
    ContDiffOn ℝ ∞ (jointGas (axis i f)) (Icc a b ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set (Vel × Vel))) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  refine ((hf.fderivWithin (m := ∞) hu (by simp)).clm_apply
    (contDiffOn_const (c := (0, phaseAxis i)))).congr ?_
  intro y hy
  let z := y.2
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) y.1 z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have h₂ := (hf.differentiableOn (by simp) y hy).hasFDerivWithinAt
  have h := (h₂.comp_hasFDerivAt (t := Icc a b ×ˢ univ) z h₁ (Eventually.of_forall fun _ => ⟨hy.1, mem_univ _⟩)).fderiv
  exact congrArg (fun d : (Vel × Vel →L[ℝ] ℝ) => d (phaseAxis i)) h

/-- The full collection of phase derivatives of a slab-smooth solution. -/
theorem jets_of_smoothOn (hab : a < b)
    (hf : ContDiffOn ℝ ∞ (jointGas f) (Icc a b ×ˢ univ)) : Jets (Icc a b) f := by
  refine ⟨fun t ht => hf.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht, mem_univ _⟩), fun I => ?_⟩
  have h : ContDiffOn ℝ ∞ (jointGas (chain I f)) (Icc a b ×ˢ univ) := by
    induction I using List.reverseRecOn with
    | nil => exact hf
    | append_singleton I i ih =>
      rw [chain_last]
      exact smoothOn_axis hab ih i
  exact h.continuousOn

/-- The within-slab time derivatives are smooth, including at the boundary. -/
theorem smoothOn_slabD (hf : ContDiffOn ℝ ∞ (jointGas f) (Icc 0 2 ×ˢ univ)) (n : ℕ) :
    ContDiffOn ℝ ∞ (jointGas (slabD n f)) (Icc 0 2 ×ˢ univ) := by
  have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)
  induction n with
  | zero => rwa [slabD_zero]
  | succ n ih =>
    refine ((ih.fderivWithin (m := ∞) (hu.prod uniqueDiffOn_univ) (by simp)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : Vel × Vel))))).congr ?_
    intro y hy
    have h₁ := (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 y.2)
    have h₂ := (ih.differentiableOn (by simp) y hy).hasFDerivWithinAt
    have hd := (h₂.comp_hasDerivWithinAt (t := Icc 0 2 ×ˢ univ) y.1 (h₁.hasDerivWithinAt (s := Icc 0 2))
      (fun _ hx => ⟨hx, mem_univ _⟩)).derivWithin (hu _ hy.1)
    rw [jointGas, slabD, iteratedDerivWithin_succ]
    exact hd

/-- The mixed regularity required in the focusing theorem holds at every
time order for the smooth approximants. -/
theorem phaseRegular_of_smoothOn (hf : ContDiffOn ℝ ∞ (jointGas f) (Icc 0 2 ×ˢ univ))
    (n : ℕ) : PhaseRegular n f := by
  have h (i : ℕ) := jets_of_smoothOn (by norm_num) (smoothOn_slabD hf i)
  refine ⟨fun x v => ?_, fun i _ => (h i).smooth, fun i _ => (h i).tensor⟩
  exact (hf.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).comp
    (f := fun t => (t,x,v)) (by fun_prop) (fun _ ht => ⟨ht, mem_univ _⟩)

end Boltzmann.Fast
