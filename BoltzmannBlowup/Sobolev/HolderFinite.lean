module

public import BoltzmannBlowup.Focused
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite local Hölder seminorms before focusing

For Remark 2 (`rem:sobolev`), the spatial Hessian at velocity zero has
finite 3/4-Hölder seminorm on every ball centred at the origin at each
time in [0,1). The bound in `FocusingSolution.spatial_holder_bounded`
may depend on the time and the radius.
-/

@[expose] public section

open Set Metric
open scoped ContDiff

namespace BoltzmannBlowup

/-- At a fixed time before focusing, a bound on the third spatial derivative
on the closed ball controls the Hölder quotients of the full Hessian. -/
theorem FocusingSolution.spatial_holder_bounded {k : Kernel} {d : ℝ} {f : Gas}
    (hf : FocusingSolution k d f) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : Vel, ‖x‖ < δ → ‖y‖ < δ → x ≠ y →
      ‖iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0) x -
        iteratedFDeriv ℝ 2 (fun z : Vel => f t z 0) y‖ / ‖x - y‖ ^ (3 / 4 : ℝ) ≤ M := by
  let g := fun z : Vel => f t z 0
  have hp : ContDiff ℝ ∞ (fun x : Vel => (x, (0 : Vel))) := contDiff_id.prodMk contDiff_const
  have hg : ContDiff ℝ ∞ g := (phase_slice_smooth (f := f) hf.smooth ht).comp hp
  have hg₃ : ContDiff ℝ (3 : ℕ) g := hg.of_le (by simp)
  obtain ⟨hc, hd⟩ := (contDiff_nat_iff_continuous_differentiable (n := 3)).mp hg₃
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vel) δ).exists_bound_of_continuousOn
    (hc 3 le_rfl).continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hδ.le))
  have hb (z : Vel) (hz : z ∈ closedBall (0 : Vel) δ) :
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 g) z‖ ≤ C := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hC z hz
  refine ⟨C * (δ + δ) ^ (1 / 4 : ℝ), by positivity, fun x y hx hy hxy => ?_⟩
  have hl := (convex_closedBall (0 : Vel) δ).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ 2 g) (fun z _ => hd 2 (by decide) z) hb
    (mem_closedBall_zero_iff.mpr hy.le) (mem_closedBall_zero_iff.mpr hx.le)
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr' : ‖x - y‖ ≤ δ + δ := (norm_sub_le x y).trans (add_le_add hx.le hy.le)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mpr
  refine hl.trans ?_
  calc
    C * ‖x - y‖ = C * ‖x - y‖ ^ (1 / 4 : ℝ) * ‖x - y‖ ^ (3 / 4 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hr, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num,
        Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le hr' (by norm_num)) hC₀) (Real.rpow_pos_of_pos hr _).le

end BoltzmannBlowup
