module

public import Landau.Focusing.Segment
public import Landau.Data.Trace

/-!
# The cusp in the spatial derivative of the trace

For (1.6) (`eq:cusp`) we pass from the time 1−sₕ to the terminal
trace. The integrated gradient bound of §4.4 makes the error negligible
on the cusp scale. Equality of radial restrictions then transfers the
result from the first coordinate to every unit vector.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Landau.Focusing
open Singularity

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- The unscaled derivative of the trace on the first coordinate line. -/
def traceGradient (g : ℝ → Phase → ℝ) (h : ℝ) : ℝ :=
  mixedTrace ![(true, (0 : Fin 3))] g (h • basisVec 0, 0)

/-- Square-root modulus at the terminal time for the primitive rate. -/
theorem terminal_modulus (ht : t ∈ Ico (0 : ℝ) 1) :
    |rateTime 1 - rateTime t| ≤ 3 * √(1 - t) := by
  have hs := sub_pos.mpr ht.2
  have hh : 1 - t ≤ √(1 - t) :=
    (Real.le_sqrt hs.le hs.le).mpr (by nlinarith [ht.1, ht.2])
  have he : rateTime 1 - rateTime t = 1 - t + 2 * √(1 - t) := by
    simp only [rateTime, sub_self, sqrt_zero]
    ring
  rw [he, abs_of_nonneg (by positivity)]
  linarith

/-- The estimate in §4.4 remains quantitative up to the time-one trace. -/
theorem gradient_tail (hg : Controlled ε C g) (ht : t ∈ Ico (0 : ℝ) 1) (h : ℝ) :
    |traceGradient g h - gradient g t h| ≤
      (3 * spatialWordConst C 1 * ε) * √(1 - t) := by
  let I : Word 1 := ![(true, (0 : Fin 3))]
  let q : Phase := (h • basisVec 0, 0)
  have hc : Continuous rateTime := by unfold rateTime; fun_prop
  have hl : Tendsto rateTime (𝓝[<] 1) (𝓝 (rateTime 1)) := hc.continuousAt.continuousWithinAt
  have h₁ := ((hg.mixedTrace_tendsto I (Bernstein.wCount_le _)).tendsto_at q).sub_const
    (mixed I 1 (g t) q)
  have h₂ := (hl.sub_const (rateTime t)).abs.const_mul (spatialWordConst C 1 * ε)
  have h₃ := le_of_tendsto_of_tendsto h₁.abs h₂ (by
    filter_upwards [eventually_preFocus] with r hr
    rw [← Real.dist_eq]
    exact hg.mixed_dist I (Bernstein.wCount_le _) hr ht q)
  refine h₃.trans ?_
  exact (mul_le_mul_of_nonneg_left (terminal_modulus ht)
    (mul_pos (spatialWordConst_pos hg 1) hg.pos).le).trans_eq (by ring)

/-- The gradient error accumulated after the intermediate time does not
contribute to the leading cusp constant. -/
theorem tail_negligible (hg : Controlled ε C g) :
    Tendsto (fun h => (traceGradient g h - gradient g (1 - cuspTime h) h) / cuspSize h)
      (𝓝[>] 0) (𝓝 0) := by
  have hw := tendsto_sqrt_cuspTime_div.const_mul (3 * spatialWordConst C 1 * ε)
  rw [mul_zero] at hw
  refine tendsto_zero_of_abs_le hw ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, tendsto_cuspEndpoint.eventually eventually_preFocus]
    with h hh ht
  rw [abs_div, abs_of_pos (cuspSize_pos hh), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (cuspSize_pos hh).le
  simpa only [sub_sub_cancel] using gradient_tail hg ht h

/-- Gradient asymptotic for the moving trace. -/
theorem traceGradient_limit (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ha : CurvatureLimit ε g) :
    Tendsto (fun h => traceGradient g h / cuspSize h) (𝓝[>] 0)
      (𝓝 (4 * (k₀ * c g * ε))) := by
  have h := (tail_negligible hg).add (gradient_limit hg hr ha)
  simpa only [sub_div, sub_add_cancel, zero_add] using h

/-- Radiality of the physical trace on the zero-velocity slice. -/
theorem trace_radial (hg : Controlled ε C g) (hr : RotationInvariant g) :
    Function.IsRadial (fun y : Vel => focusTrace ε g (y, 0)) := by
  intro x y hxy
  have h₁ := hg.movingTrace_tendsto.tendsto_at (x, 0)
  have h₂ := hg.movingTrace_tendsto.tendsto_at (y, 0)
  refine congrArg (fun r => ε * r) (tendsto_nhds_unique h₁ (h₂.congr' ?_))
  filter_upwards [eventually_preFocus] with t ht
  exact (space_radial hr ht hxy).symm

/-- All unit radial derivatives equal the derivative on the coordinate ray. -/
theorem trace_deriv_eq (hg : Controlled ε C g) (hr : RotationInvariant g)
    (e : Vel) (he : ‖e‖ = 1) (h : ℝ) :
    fderiv ℝ (fun x => focusTrace ε g (x, 0)) (h • e) e = ε * traceGradient g h := by
  have hd : Differentiable ℝ (fun x : Vel => focusTrace ε g (x, 0)) :=
    (hg.focusTrace_c1.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const _))
  rw [← ray_deriv hd e, radial_ray_eq (trace_radial hg hr) (he.trans (norm_basisVec 0).symm),
    ray_deriv hd, hg.focusTrace_spatial]
  rfl

/-- The exact spatial cusp (1.6), with the same coefficient as (1.5). -/
theorem cusp_law (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ha : CurvatureLimit ε g) (e : Vel) (he : ‖e‖ = 1) :
    Tendsto (fun h : ℝ => fderiv ℝ (fun x => focusTrace ε g (x, 0)) (h • e) e /
      (h * √(log (1 / h)))) (𝓝[>] 0) (𝓝 (4 * k₀ * c g * ε ^ 2)) := by
  have hl := (traceGradient_limit hg hr ha).const_mul ε
  rw [show ε * (4 * (k₀ * c g * ε)) = 4 * k₀ * c g * ε ^ 2 by ring] at hl
  apply hl.congr
  intro h
  rw [trace_deriv_eq hg hr e he, cuspSize, mul_div_assoc]

end Landau.Focusing
