module

public import Landau.Focusing.Hessian
public import Landau.Focusing.Scale
public import Landau.Singularity.Interpolation

/-!
# The gradient on the intermediate slice

Last paragraph of §4.5. Rather than integrate over [0,h], we apply
the mean value theorem to the first spatial derivative. Its value at
zero vanishes by symmetry. Any point selected in this segment satisfies
the scaled region condition, so the same limit holds for the slope.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Landau.Focusing
open Singularity

/-- The first spatial derivative on the first coordinate ray at v=0. -/
def gradient (g : ℝ → Phase → ℝ) (t r : ℝ) : ℝ :=
  mixed ![(true, (0 : Fin 3))] 1 (g t) (r • basisVec 0, 0)

variable {ε t h : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- The word defining the gradient differentiates once more to the diagonal entry. -/
theorem gradient_deriv (hg : Controlled ε C g) (ht : t ∈ Ico (0 : ℝ) 1) (r : ℝ) :
    HasDerivAt (gradient g t) (diagonal g t (r • basisVec 0)) r := by
  have he : Bernstein.prepend (true, (0 : Fin 3)) ![(true, (0 : Fin 3))] = xx 0 0 := by
    funext i
    fin_cases i <;> rfl
  unfold gradient diagonal
  simpa only [zero_add, he] using
    spatial_line_deriv ![(true, (0 : Fin 3))] 0 (hg.smooth _ ht) 0 r

/-- The first spatial derivative is zero at the centre by symmetry. -/
theorem gradient_zero (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : t ∈ Ico (0 : ℝ) 1) : gradient g t 0 = 0 := by
  have hd := (hg.smooth _ ht).differentiable (by simp)
  have he := radial_deriv_zero (space_radial hr ht)
    ((space_smooth (hg.smooth _ ht)).differentiable (by simp)) (basisVec 0)
  have hi : HasFDerivAt (fun y : Vel => (y, (0 : Vel))) (ContinuousLinearMap.inl ℝ Vel Vel) 0 :=
    (hasFDerivAt_id 0).prodMk (hasFDerivAt_const _ _)
  have hf := ((hd (0, 0)).hasFDerivAt.comp (f := fun y : Vel => (y, (0 : Vel))) 0 hi).fderiv
  change fderiv ℝ (g t ∘ (fun y : Vel => (y, (0 : Vel)))) 0 (basisVec 0) = _ at he
  rw [hf] at he
  simpa [gradient, Bernstein.directional, dir] using he

/-- One point in the segment suffices to evaluate the gradient increment. -/
theorem segment (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : t ∈ Ico (0 : ℝ) 1) (hh : 0 < h) :
    ∃ r ∈ Ioo 0 h, diagonal g t (r • basisVec 0) = gradient g t h / h := by
  have hc : Continuous (gradient g t) :=
    continuous_iff_continuousAt.mpr fun r => (gradient_deriv hg ht r).continuousAt
  obtain ⟨r, h₁, h₂⟩ := exists_hasDerivAt_eq_slope (gradient g t)
    (fun r => diagonal g t (r • basisVec 0)) hh hc.continuousOn
    (fun r _ => gradient_deriv hg ht r)
  exact ⟨r, h₁, by simpa only [gradient_zero hg hr ht, sub_zero] using h₂⟩

/-- At time 1−sₕ the Hessian asymptotic holds along every path lying
eventually in the segment, with spatial logarithmic normalisation. -/
theorem segment_limit (hg : Controlled ε C g) (ha : CurvatureLimit ε g) {r : ℝ → ℝ}
    (hr : ∀ᶠ h in 𝓝[>] (0 : ℝ), r h ∈ Ioo 0 h) :
    Tendsto (fun h => diagonal g (1 - cuspTime h) (r h • basisVec 0) / √(log (1 / h)))
      (𝓝[>] 0) (𝓝 (4 * (k₀ * c g * ε))) := by
  have hx : Tendsto (fun h => regionSize (1 - cuspTime h) (r h • basisVec 0))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => mul_nonneg (norm_nonneg _) (D_pos (M_pos _)).le)
      ?_ tendsto_scaled_width
    filter_upwards [hr] with h hh
    rw [regionSize, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1,
      norm_basisVec, mul_one]
    exact mul_le_mul_of_nonneg_right hh.2.le (D_pos (M_pos _)).le
  have h := (diagonal_limit hg ha tendsto_cuspEndpoint hx).mul tendsto_sqrt_log_cuspTime
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_M.comp tendsto_cuspTime).eventually_gt_atTop 1] with u hu
  rw [sub_sub_cancel]
  exact div_mul_div_cancel₀ (sqrt_pos.mpr (log_pos hu)).ne'

/-- Asymptotic for the spatial gradient just before the final interval. -/
theorem gradient_limit (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ha : CurvatureLimit ε g) :
    Tendsto (fun h => gradient g (1 - cuspTime h) h / cuspSize h)
      (𝓝[>] 0) (𝓝 (4 * (k₀ * c g * ε))) := by
  have hsel (h : ℝ) : ∃ r, 0 < h → 1 - cuspTime h ∈ Ico (0 : ℝ) 1 →
      r ∈ Ioo 0 h ∧ diagonal g (1 - cuspTime h) (r • basisVec 0) =
        gradient g (1 - cuspTime h) h / h := by
    by_cases hs : 0 < h ∧ 1 - cuspTime h ∈ Ico (0 : ℝ) 1
    · obtain ⟨r, h₁, h₂⟩ := segment hg hr hs.2 hs.1
      exact ⟨r, fun _ _ => ⟨h₁, h₂⟩⟩
    exact ⟨0, fun h₁ h₂ => (hs ⟨h₁, h₂⟩).elim⟩
  choose r h using hsel
  have h₁ : ∀ᶠ u in 𝓝[>] (0 : ℝ), r u ∈ Ioo 0 u ∧
      diagonal g (1 - cuspTime u) (r u • basisVec 0) = gradient g (1 - cuspTime u) u / u := by
    filter_upwards [eventually_mem_nhdsWithin, tendsto_cuspEndpoint.eventually eventually_preFocus]
      with u hu ht
    exact h u hu ht
  apply (segment_limit hg ha (r := r) (h₁.mono fun _ h => h.1)).congr'
  filter_upwards [h₁] with u hu
  rw [hu.2, cuspSize, div_mul_eq_div_div]

end Landau.Focusing
