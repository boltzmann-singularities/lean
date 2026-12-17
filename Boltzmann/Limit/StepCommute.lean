module

public import Boltzmann.Limit.Expansion
public import Boltzmann.Limit.Step
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Commutation through the integral along free lines

In the moving frame all tangent fields of §4 are independent of time.
Continuity of the first-order fields gives continuity of the derivative
under the integral. Iteration of the one-field identity gives the exact
commutator for every word.

Section 4 (`sec:construction`). See `word_phaseStep` and `phaseStep_smooth`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory
open scoped ContDiff

variable {s T t p : ℝ} {g q : Gas}

private theorem movingFrame_diff {f : Gas}
    (hf : Differentiable ℝ (fun z : Vel × Vel => f t z.1 z.2)) :
    Differentiable ℝ (movingFrame f t) :=
  hf.comp (f := fun z : Vel × Vel => (z.1 + t • z.2, z.2)) (by fun_prop)

private theorem diff_of_movingFrame {f : Gas} (hf : Differentiable ℝ (movingFrame f t)) :
    Differentiable ℝ (fun z : Vel × Vel => f t z.1 z.2) := by
  have h := hf.comp (f := fun z : Vel × Vel => (z.1 - t • z.2, z.2)) (by fun_prop)
  simpa only [Function.comp_def, movingFrame, sub_add_cancel] using h

private theorem movingFrame_continuous (hq : WeightedSlab p s T q) :
    ContinuousOn (fun z : (Vel × Vel) × ℝ => movingFrame q z.2 z.1) (univ ×ˢ Icc s T) :=
  hq.continuous.comp (f := fun z : (Vel × Vel) × ℝ =>
    (z.2, z.1.1 + z.2 • z.1.2, z.1.2)) (by fun_prop) (fun _ hz => ⟨hz.2, mem_univ _⟩)

private theorem movingFrame_fderiv_continuous (hq : SmoothSlab p s T q) :
    ContinuousOn (fun z : (Vel × Vel) × ℝ => fderiv ℝ (movingFrame q z.2) z.1)
      (univ ×ˢ Icc s T) := by
  have h (Z : TransportField) :
      ContinuousOn (fun z : (Vel × Vel) × ℝ =>
        fderiv ℝ (movingFrame q z.2) z.1 (Z.dir 0 z.1)) (univ ×ˢ Icc s T) := by
    refine (movingFrame_continuous (hq.words [Z])).congr ?_
    intro z hz
    exact (Z.movingFrame_act ((hq.smooth z.2 hz.2).differentiable (by simp))
      z.1.1 z.1.2).symm
  have ha (i : PhaseIndex) :
      ContinuousOn (fun z : (Vel × Vel) × ℝ =>
        fderiv ℝ (movingFrame q z.2) z.1 (phaseAxis i)) (univ ×ˢ Icc s T) := by
    cases i with
    | inl i => exact h (.space i)
    | inr i => simpa [TransportField.dir, phaseAxis] using h (.boost i)
  rw [continuousOn_clm_apply]
  intro y
  rw [← sum_phaseAxis y]
  simp_rw [map_sum, map_smul]
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_const (c := phaseComponent y i)).smul (ha i)

private theorem movingFrame_step_derivative (hg : KernelSmooth p s g)
    (hq : SmoothSlab p s T q) (ht : t ∈ Icc s T) (z : Vel × Vel) :
    HasFDerivAt (movingFrame (phaseStep s g q) t)
      (fderiv ℝ (movingFrame g s) z + ∫ r in s..t, fderiv ℝ (movingFrame q r) z) z := by
  rw [movingFrame_phaseStep]
  have hi : uIcc s t ⊆ Icc s T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hg' := movingFrame_diff (hg.smooth.differentiable (by simp))
  refine (hg' z).hasFDerivAt.add ?_
  apply intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (f := fun z r => movingFrame q r z) (u := univ) Filter.univ_mem
  · exact (movingFrame_continuous (hq.words [])).mono (prod_mono_right hi)
  · intro r hr
    exact (movingFrame_diff ((hq.smooth r (hi hr)).differentiable (by simp))).differentiableOn
  · exact (movingFrame_fderiv_continuous hq).mono (prod_mono_right hi)

private theorem phaseStep_differentiable (hg : KernelSmooth p s g)
    (hq : SmoothSlab p s T q) (ht : t ∈ Icc s T) :
    Differentiable ℝ (fun z : Vel × Vel => phaseStep s g q t z.1 z.2) :=
  diff_of_movingFrame fun z => (movingFrame_step_derivative hg hq ht z).differentiableAt

/-- One commutation through the inhomogeneous transport step. -/
theorem act_phaseStep (hg : KernelSmooth p s g) (hq : SmoothSlab p s T q)
    (ht : t ∈ Icc s T) (Z : TransportField) :
    Z.act (phaseStep s g q) t = phaseStep s (Z.act g) (Z.act q) t := by
  have hi : uIcc s t ⊆ Icc s T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have he (y v : Vel) : movingFrame (Z.act (phaseStep s g q)) t (y, v) =
      movingFrame (phaseStep s (Z.act g) (Z.act q)) t (y, v) := by
    have hint : IntervalIntegrable (fun r => fderiv ℝ (movingFrame q r) (y, v)) volume s t :=
      ((movingFrame_fderiv_continuous hq).comp
        (f := fun r => ((y, v), r)) (by fun_prop) (fun _ hr => ⟨mem_univ _, hi hr⟩)).intervalIntegrable
    rw [Z.movingFrame_act (phaseStep_differentiable hg hq ht),
      movingFrame_phaseStep s t (Z.act g) (Z.act q),
      (movingFrame_step_derivative hg hq ht (y, v)).fderiv, add_apply]
    dsimp only
    rw [Z.movingFrame_act (hg.smooth.differentiable (by simp)),
      ContinuousLinearMap.intervalIntegral_apply hint]
    apply congrArg (_ + ·)
    apply intervalIntegral.integral_congr
    intro r hr
    exact (Z.movingFrame_act ((hq.smooth r (hi hr)).differentiable (by simp)) y v).symm
  funext x v
  simpa only [movingFrame, sub_add_cancel] using he (x - t • v) v

/-- Every word commutes with the free transport integral. -/
theorem word_phaseStep (hg : KernelSmooth p s g) (hq : SmoothSlab p s T q)
    (ht : t ∈ Icc s T) (I : List TransportField) :
    word I (phaseStep s g q) t = phaseStep s (word I g) (word I q) t := by
  induction I with
  | nil => rfl
  | cons Z I ih =>
    exact (word_congr ih [Z]).trans (act_phaseStep (hg.commute I) (hq.commute I) ht Z)

/-- Integration along characteristics preserves the full smooth weighted class. -/
theorem phaseStep_smooth (hs : s ≤ T) (hg : KernelSmooth p s g)
    (hq : SmoothSlab p s T q) : SmoothSlab p s T (phaseStep s g q) := by
  constructor
  · intro t ht
    apply contDiff_of_differentiable_words
    intro I
    simp only [word_phaseStep hg hq ht I]
    exact phaseStep_differentiable (hg.commute I) (hq.commute I) ht
  · intro I
    exact (phaseStep_weighted hs (hg.commute I).slice (hq.words I)).congr
      fun t ht => (word_phaseStep hg hq ht I).symm

end Boltzmann
