module

public import BoltzmannBlowup.Fluid.CompactProfile.Tensor

/-!
# Strict positivity of the scaled lower limit

For `eq:profile`, evaluating at similarity time one bounds the scaled
gradient near the terminal time. The real liminf can therefore be used
directly. Its positivity is unchanged by replacing the column sum
norm by the Euclidean matrix norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

variable {T : ℝ} {w : Field} {dw : Gradient}

/-- The real liminf of a nonnegative, eventually bounded function is
positive precisely when the function is eventually bounded away from zero. -/
theorem positive_liminf_iff {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hb : ∃ C, ∀ᶠ t in 𝓝[<] T, f t ≤ C) :
    0 < liminf f (𝓝[<] T) ↔ ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ f t := by
  constructor
  · intro hl
    obtain ⟨c,hc,he⟩ := exists_between hl
    have h := isBoundedUnder_of_eventually_ge (f := 𝓝[<] T) (u := f) (.of_forall hf)
    exact ⟨c,hc,(eventually_lt_of_lt_liminf he h).mono fun _ hx => hx.le⟩
  · rintro ⟨c,hc,he⟩
    obtain ⟨C,hC⟩ := hb
    exact hc.trans_le (le_liminf_of_le
      (isBoundedUnder_of_eventually_le hC).isCoboundedUnder_ge he)

/-- Uniform bound on the scaled homogeneous norms near the terminal
time, from compactness of the closure of the path family. -/
theorem RelativeCompact.bounded (h : RelativeCompact T w) (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t))
    (hw : ∀ t ∈ Ico 0 T, Weak (atTime w dw t)) :
    ∃ C, ∀ᶠ t in 𝓝[<] T, Real.sqrt (ell T t) * grad (atTime w dw t) ≤ C := by
  obtain ⟨f,hf,hk⟩ := h
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  refine ⟨C,?_⟩
  filter_upwards [eventually_ell_mem hT,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t hr ht ht'
  have ht₀ : t ∈ Ico 0 T := ⟨le_of_lt ht',ht⟩
  let r : ↥(scaleRange T) := ⟨ell T t,hr⟩
  let s : ↥profileWindow := ⟨1,by norm_num [profileWindow]⟩
  have hv : value (f r s) =ᵐ[volume] (scale (ell T t) (atTime w dw t)).1 := by
    change value (f r s) =ᵐ[volume] rescale (ell T t) (w t)
    rw [← profilePath_one w (show t < T from ht).le]
    exact hf r s
  have hn := norm_of_velocity ((hm t ht₀).dilate hr.1) ((hw t ht₀).dilate hr.1) hv
  rw [← grad_scale (hm t ht₀) hr.1]
  refine (grad_le_size _).trans (hn.ge.trans ?_)
  exact ((f r).norm_coe_le_norm s).trans (hC (f r) (subset_closure (mem_range_self r)))

/-- The lower bound with the column sum convention. -/
theorem RelativeCompact.lower_iff (h : RelativeCompact T w) (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t))
    (hw : ∀ t ∈ Ico 0 T, Weak (atTime w dw t)) :
    0 < liminf (fun t => Real.sqrt (ell T t) * grad (atTime w dw t)) (𝓝[<] T) ↔
    ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * grad (atTime w dw t) :=
  positive_liminf_iff (fun _ => mul_nonneg (Real.sqrt_nonneg _) (grad_nonneg _))
    (h.bounded hT hm hw)

/-- The actual liminf with Euclidean tensor norm is positive exactly
under the eventual lower bound used in the proof of the manuscript. -/
theorem RelativeCompact.liminf_iff (h : RelativeCompact T w) (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, FiniteX (atTime w dw t))
    (hw : ∀ t ∈ Ico 0 T, Weak (atTime w dw t)) :
    0 < liminf (fun t => Real.sqrt (ell T t) * homogeneous (dw t)) (𝓝[<] T) ↔
    ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * grad (atTime w dw t) := by
  have ht₀ : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
      with t ht ht'
    exact ⟨le_of_lt ht',ht⟩
  have hd : ∀ᶠ t in 𝓝[<] T, Real.sqrt (ell T t) * homogeneous (dw t) ≤
      Real.sqrt (ell T t) * grad (atTime w dw t) :=
    ht₀.mono fun t ht => mul_le_mul_of_nonneg_left (homogeneous_le_grad (hm t ht))
      (Real.sqrt_nonneg _)
  obtain ⟨C,hC⟩ := h.bounded hT hm hw
  rw [positive_liminf_iff (f := fun t => Real.sqrt (ell T t) * homogeneous (dw t))
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
    ⟨C,(hd.and hC).mono fun _ hx => hx.1.trans hx.2⟩]
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨c,hc,(he.and hd).mono fun _ hx => hx.1.trans hx.2⟩
  · rintro ⟨c,hc,he⟩
    refine ⟨c / Real.sqrt 3,by positivity,?_⟩
    filter_upwards [he,ht₀] with t hx ht
    rw [div_le_iff₀ (by positivity)]
    exact hx.trans ((mul_le_mul_of_nonneg_left (grad_le_homogeneous (hm t ht))
      (Real.sqrt_nonneg _)).trans_eq (by simp only [atTime]; ring))

end BoltzmannBlowup.Fluid.CompactProfile
