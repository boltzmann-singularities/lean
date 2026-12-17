module

public import Boltzmann.Limit.Approximation
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Joint continuity of the commuted fields

A bound for two more commutations controls the error in the difference
quotient along a field flow. The error is uniform on the whole subslab.
This gives joint continuity from continuity of the uncommuted solution
and the bounds already obtained by approximation in §4.

Section 4 (`sec:construction`). See `smoothSlab_of_bounded` and `SmoothIteration.solution`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology Fast
open scoped ContDiff

private theorem difference_quotient_error {f f' f'' : ℝ → ℝ} {B a : ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : ∀ r, HasDerivAt f' (f'' r) r)
    (hb : 0 ≤ B) (hB : ∀ r, |f'' r| ≤ B) (ha : 0 < a) :
    dist (f' 0) ((f a - f 0) / a) ≤ B * a := by
  have h₀ : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have h₁ : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have hL (r : ℝ) (hr : r ∈ Icc 0 a) : ‖f' r - f' 0‖ ≤ B * a := by
    have h := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := f'') (fun t _ => (hf' t).hasDerivWithinAt) (fun t _ => hB t) h₀ hr
    rw [sub_zero, Real.norm_of_nonneg hr.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hr.2 hb)
  have hd (r : ℝ) : HasDerivAt (fun u => f u - u * f' 0) (f' r - f' 0) r := by
    simpa only [one_mul] using (hf r).fun_sub ((hasDerivAt_id' r).mul_const (f' 0))
  have h := (convex_Icc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => f' r - f' 0) (fun r _ => (hd r).hasDerivWithinAt) hL h₀ h₁
  rw [zero_mul, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha] at h
  rw [dist_comm, Real.dist_eq, div_sub' ha.ne', abs_div, abs_of_pos ha,
    div_le_iff₀ ha]
  convert h using 2
  ring

variable {p s T t C M : ℝ} {Q : ℕ → Gas → Gas → Gas} {g : Gas}

/-- Continuity of a field derivative by uniform approximation along the corresponding flow. -/
theorem continuousOn_act_of_bounded (hp : 0 ≤ p)
    (hs : ∀ t ∈ Icc s T, ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2))
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) (Icc s T ×ˢ univ))
    (Z : TransportField)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s T, SliceBound p t B (Z.act (Z.act g))) :
    ContinuousOn (fun z : ℝ × Vel × Vel => Z.act g z.1 z.2.1 z.2.2) (Icc s T ×ˢ univ) := by
  obtain ⟨B, hB, h⟩ := hb
  let U (a : ℝ) (z : ℝ × Vel × Vel) :=
    (pull Z a g z.1 z.2.1 z.2.2 - g z.1 z.2.1 z.2.2) / a
  have hu (a : ℝ) : ContinuousOn (U a) (Icc s T ×ˢ univ) := by
    have hflow : Continuous (fun z : ℝ × Vel × Vel => (z.1, flow Z z.1 a z.2)) := by
      cases Z <;> simp only [flow] <;> fun_prop
    have hpull : ContinuousOn (fun z : ℝ × Vel × Vel => pull Z a g z.1 z.2.1 z.2.2)
        (Icc s T ×ˢ univ) :=
      hc.comp (f := fun z : ℝ × Vel × Vel => (z.1, flow Z z.1 a z.2)) hflow.continuousOn
        (fun _ hz => ⟨hz.1, mem_univ _⟩)
    exact (hpull.sub hc).div_const a
  have ht : Tendsto (fun a => B * a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hlim.const_mul B
  apply TendstoUniformlyOn.continuousOn (F := U) (p := 𝓝[>] (0 : ℝ)) _
    (Eventually.of_forall hu).frequently
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hε)] with a ha hε'
  intro z hz
  have h₁ := hs z.1 hz.1
  have h₂ := word_contDiff h₁ [Z]
  have hD (b : ℝ) : |pull Z b (Z.act (Z.act g)) z.1 z.2.1 z.2.2| ≤ B :=
    (h z.1 hz.1 _ _).trans (mul_le_of_le_one_right hB (W_le_one hp _ _ _))
  have hh := difference_quotient_error
    (fun b => hasDerivAt_pull Z b h₁ z.2.1 z.2.2)
    (fun b => hasDerivAt_pull Z b h₂ z.2.1 z.2.2) hB hD ha
  simpa only [pull_zero, U] using hh.trans_lt hε'

/-- Joint weighted continuity of every word under uniform slice bounds. -/
theorem smoothSlab_of_bounded (hp : 0 ≤ p)
    (hs : ∀ t ∈ Icc s T, ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2))
    (hc : ContinuousOn (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) (Icc s T ×ˢ univ))
    (hb : ∀ I, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc s T, SliceBound p t B (word I g)) :
    SmoothSlab p s T g := by
  refine ⟨hs, fun I => ⟨?_, hb I⟩⟩
  induction I with
  | nil => exact hc
  | cons Z I ih =>
    exact continuousOn_act_of_bounded hp (fun t ht => word_contDiff (hs t ht) I)
      ih Z (hb (Z :: Z :: I))

/-- The known solution is smooth with continuous weighted words on the short slab. -/
theorem SmoothIteration.solution (h : SmoothIteration p s T C M Q g) (hp : 0 ≤ p)
    (hg : WeightedSlab p s T g) (hb : ∀ r ∈ Icc s T, SliceBound p r M g)
    (he : ∀ r ∈ Icc s T, g r = phaseStep s g (Q 0 g g) r) :
    SmoothSlab p s T g := by
  obtain ⟨hs, hbound⟩ := smooth_slices_of_approximation hp h.interval h.smooth h.words
    (h.converges hg hb he)
  exact smoothSlab_of_bounded hp hs hg.continuous hbound

end Boltzmann
