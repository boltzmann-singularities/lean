module

public import Boltzmann.Fast.Evolution

/-!
# Joint smoothness from the time recurrence

The phase and time derivatives in the induction in §5 combine to
give genuine joint smoothness. On a closed interval this includes the
one-sided derivatives. We also record the easy reverse implication
for the globally smooth reference profiles.

Section 5 (`sec:limit`). See `Fast.TimeOn.jointDerivative` and `Fast.smooth_of_evolution`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {a b γ : ℝ} {μ : Measure ℝ} {f g F : Gas}

/-- On a jointly smooth profile a phase coordinate derivative is a
directional derivative of the full function. -/
theorem smooth_axis (hf : ContDiff ℝ ∞ (jointGas f)) (i : PhaseIndex) :
    ContDiff ℝ ∞ (jointGas (axis i f)) := by
  have he : jointGas (axis i f) =
      fun y => fderiv ℝ (jointGas f) y (0, phaseAxis i) := by
    funext y
    let z := y.2
    have h₁ := (hasFDerivAt_const (𝕜 := ℝ) y.1 z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have h₂ := (hf.differentiable (by simp) y).hasFDerivAt
    have h := (h₂.comp z h₁).fderiv
    exact congrArg (fun d : (Vel × Vel →L[ℝ] ℝ) => d (phaseAxis i)) h
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Global joint smoothness supplies the initial phase regularity. -/
theorem jets_of_smooth (S : Set ℝ) (hf : ContDiff ℝ ∞ (jointGas f)) : Jets S f := by
  refine ⟨fun t _ => hf.comp ((contDiff_const (c := t)).prodMk contDiff_id), fun I => ?_⟩
  have h : ContDiff ℝ ∞ (jointGas (chain I f)) := by
    induction I using List.reverseRecOn with
    | nil => exact hf
    | append_singleton I i ih =>
      rw [chain_last]
      exact smooth_axis ih i
  exact h.continuous.continuousOn

/-- Write the full derivative from one time and six Cartesian phase entries. -/
def jointDerivative (f g : Gas) (y : ℝ × Vel × Vel) : (ℝ × Vel × Vel) →L[ℝ] ℝ :=
  jointGas g y • ContinuousLinearMap.fst ℝ ℝ (Vel × Vel) +
    (∑ i, jointGas (axis i f) y • component i).comp (ContinuousLinearMap.snd ℝ ℝ (Vel × Vel))

/-- The derivative is valid even at the endpoints. -/
theorem TimeOn.jointDerivative (h : TimeOn (Icc a b) f g)
    (hf : Jets (Icc a b) f) (hg : Jets (Icc a b) g)
    {z : ℝ × Vel × Vel} (hz : z ∈ Icc a b ×ˢ univ) :
    HasFDerivWithinAt (jointGas f) (Fast.jointDerivative f g z) (Icc a b ×ˢ univ) z := by
  have ht := h
  have hd := phase_from_lines (F := atTime f z.1)
    (D := fun i => atTime (Fast.axis i f) z.1)
    (fun i => (hf.axis i).continuous.atTime hz.1)
    (hasDerivAt_axis ((hf.smooth _ hz.1).differentiable (by simp))) z.2
  exact joint_from_phase (convex_Icc _ _) hg.continuous ht hz hd

/-- The recurrence and the existence of all phase derivatives give full
joint smoothness, without any extension past the outer times. -/
theorem smooth_of_evolution (hab : a < b)
    (h : ∀ n, Evolution (Icc a b) γ μ F f n) :
    ContDiffOn ℝ ∞ (jointGas f) (Icc a b ×ˢ univ) := by
  let D (i : ℕ) := withinD (Icc a b) i f
  have hj (i : ℕ) : Jets (Icc a b) (D i) := (h i).jets i le_rfl
  have ht (i : ℕ) : TimeOn (Icc a b) (D i) (D (i + 1)) := (h (i+1)).time i (by omega)
  have hu : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set (Vel × Vel))) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hd (n i : ℕ) (I : List PhaseIndex) :
      ContDiffOn ℝ n (jointGas (chain I (D i))) (Icc a b ×ˢ univ) := by
    induction n generalizing i I with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (hj i).joint I
    | succ n ih =>
      have h₁ := (ht i).chain (hj i) (hj (i+1)) I
      have h₂ := fun z hz =>
        h₁.jointDerivative ((hj i).chain I) ((hj (i+1)).chain I) (z := z) hz
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
      refine ⟨fun z hz => (h₂ z hz).differentiableWithinAt, by simp, ?_⟩
      have ha : ContDiffOn ℝ n
          (fun z => ∑ j, jointGas (axis j (chain I (D i))) z • component j)
          (Icc a b ×ˢ univ) := by
        refine ContDiffOn.sum fun j _ => ?_
        rw [← chain_last]
        exact (ih i _).smul contDiffOn_const
      have hd : ContDiffOn ℝ n
          (jointDerivative (chain I (D i)) (chain I (D (i+1)))) (Icc a b ×ˢ univ) :=
        ((ih (i+1) I).smul contDiffOn_const).add (ha.clm_comp contDiffOn_const)
      exact hd.congr fun z hz => (h₂ z hz).fderivWithin (hu z hz)
  refine contDiffOn_infty.mpr fun n => ?_
  simpa only [chain_nil, D, withinD_zero] using hd n 0 []

end Boltzmann.Fast
