module

public import Boltzmann.Limit.Slab
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration along free characteristics

The local evolution in §4 starts from a slice at time `s` and adds a
source integral along each characteristic. We prove continuity on the
closed slab, the sharp factor `T-s` in the weighted bound, and the
corresponding identity for differences.

Section 4 (`sec:construction`). See `phaseStep_continuous` and `phaseStep_weighted`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory

/-- Free flight from the slice at `s` with an inhomogeneous source. -/
def phaseStep (s : ℝ) (g q : Gas) : Gas := fun t x v =>
  movingFrame g s (x - t • v, v) + ∫ r in s..t, movingFrame q r (x - t • v, v)

variable {s T t p B D : ℝ} {g q q' : Gas}

/-- In the transported coordinates the spatial arguments are fixed. -/
theorem movingFrame_phaseStep (s t : ℝ) (g q : Gas) :
    movingFrame (phaseStep s g q) t =
      fun z => movingFrame g s z + ∫ r in s..t, movingFrame q r z := by
  funext z
  simp [movingFrame, phaseStep]

/-- The transported weight on the line ending at `(t,x,v)`. -/
theorem W_at_start (p s t : ℝ) (x v : Vel) :
    W p s (x - t • v + s • v) v = W p t x v := by
  rw [W_on_characteristic, ← W_on_characteristic p t, sub_add_cancel]

/-- The integral alone costs one power of the elapsed time. -/
theorem integral_movingFrame_bound (ht : t ∈ Icc s T) (hD : 0 ≤ D)
    (hq : ∀ r ∈ Icc s T, SliceBound p r D q) (x v : Vel) :
    |∫ r in s..t, movingFrame q r (x - t • v, v)| ≤ (T - s) * D * W p t x v := by
  rw [← Real.norm_eq_abs]
  have hw : 0 < W p t x v := W_pos _ _ _ _
  apply le_trans (b := D * W p t x v * |t - s|)
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have hr' := uIoc_subset_uIcc hr
    rw [uIcc_of_le ht.1] at hr'
    rw [Real.norm_eq_abs]
    exact (hq r ⟨hr'.1, hr'.2.trans ht.2⟩ (x - t • v + r • v) v).trans_eq
      (by rw [W_at_start])
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm _ (t-s), ← mul_assoc]
    gcongr
    exact ht.2

/-- The weighted size of a step is affine in the source bound. -/
theorem phaseStep_bound (ht : t ∈ Icc s T) (hD : 0 ≤ D)
    (hg : SliceBound p s B g) (hq : ∀ r ∈ Icc s T, SliceBound p r D q) :
    SliceBound p t (B + (T - s) * D) (phaseStep s g q) := by
  intro x v
  rw [add_mul]
  have hh := hg (x - t • v + s • v) v
  rw [W_at_start] at hh
  exact (abs_add_le _ _).trans (add_le_add hh (integral_movingFrame_bound ht hD hq x v))

/-- Subtraction cancels identical data, even if the source functions themselves
are regular only on the specified subslab. -/
theorem phaseStep_sub (g : Gas) (ht : t ∈ Icc s T) (hq : WeightedSlab p s T q)
    (hq' : WeightedSlab p s T q') (x v : Vel) :
    (phaseStep s g q - phaseStep s g q') t x v =
      ∫ r in s..t, movingFrame (q - q') r (x - t • v, v) := by
  have hi : uIcc s t ⊆ Icc s T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have h₁ := ((hq.line (x - t • v) v).mono hi).intervalIntegrable (μ := volume)
  have h₂ := ((hq'.line (x - t • v) v).mono hi).intervalIntegrable (μ := volume)
  simp only [Pi.sub_apply, phaseStep, movingFrame, add_sub_add_left_eq_sub]
  rw [intervalIntegral.integral_sub h₁ h₂]

/-- Joint continuity on a closed subslab, including when `s = T`. -/
theorem phaseStep_continuous (hs : s ≤ T) (hg : KernelSlice p s g)
    (hq : WeightedSlab p s T q) :
    ContinuousOn (fun z : ℝ × Vel × Vel => phaseStep s g q z.1 z.2.1 z.2.2)
      (Icc s T ×ˢ univ) := by
  let τ (r : ℝ) := max s (min r T)
  have hτ : Continuous τ := by unfold τ; fun_prop
  have hmem (r : ℝ) : τ r ∈ Icc s T := ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩
  let H (z : ℝ × Vel × Vel) (r : ℝ) := movingFrame q (τ r)
    (z.2.1 - z.1 • z.2.2, z.2.2)
  have hc : Continuous (Function.uncurry H) :=
    hq.continuous.comp_continuous
      (f := fun z : (ℝ × Vel × Vel) × ℝ =>
        (τ z.2, z.1.2.1 - z.1.1 • z.1.2.2 + τ z.2 • z.1.2.2, z.1.2.2))
      (by fun_prop) (fun z => ⟨hmem _, mem_univ _⟩)
  have hI : Continuous (fun z : ℝ × Vel × Vel => ∫ r in s..z.1, H z r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_fst
  have hg' : Continuous (fun z : ℝ × Vel × Vel =>
      movingFrame g s (z.2.1 - z.1 • z.2.2, z.2.2)) :=
    hg.continuous.comp (f := fun z : ℝ × Vel × Vel =>
      (z.2.1 - z.1 • z.2.2 + s • z.2.2, z.2.2)) (by fun_prop)
  refine (hg'.add hI).continuousOn.congr ?_
  intro z hz
  apply congrArg (_ + ·)
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hz.1.1] at hr
  have he : τ r = r := max_eq_right (hr.1.trans_eq
    (min_eq_left (hr.2.trans hz.1.2)).symm) |>.trans (min_eq_left (hr.2.trans hz.1.2))
  simp only [H, he]

/-- Weighted continuity is preserved by the inhomogeneous transport step. -/
theorem phaseStep_weighted (hs : s ≤ T) (hg : KernelSlice p s g)
    (hq : WeightedSlab p s T q) : WeightedSlab p s T (phaseStep s g q) := by
  obtain ⟨B, hB, hb⟩ := hg.bound
  obtain ⟨D, hD, hd⟩ := hq.bound
  exact ⟨phaseStep_continuous hs hg hq, B + (T - s) * D,
    add_nonneg hB (mul_nonneg (sub_nonneg.mpr hs) hD),
    fun _ ht => phaseStep_bound ht hD hb hd⟩

end Boltzmann
