module

public import Landau.Hydro.Ratios
public import Landau.Kernel.Sizes
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Logarithmic derivatives of the focusing scales

At the integration step in §4.5, the differential of the scale relation
is −ds/s = (2 + o(1)) dm/m. We compute both derivatives exactly, then
compare H₂* to the physical time derivative of √(log M(1−t)).
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology

namespace Landau.Focusing

/-- Positive factor in the logarithmic differential −ds/s = α(m) dm/m. -/
def scaleSlope (m : ℝ) : ℝ := 2 + m / (exp 1 + m) / (4 * L m)

/-- The logarithmic slope has a strictly positive absolute value. -/
theorem scaleSlope_pos {m : ℝ} (hm : 0 < m) : 0 < scaleSlope m := by
  have := L_pos hm.le
  unfold scaleSlope
  positivity

/-- The logarithmic correction in the differential tends to zero. -/
theorem tendsto_scaleSlope : Tendsto scaleSlope atTop (𝓝 2) := by
  have h : Tendsto (fun m : ℝ => m / (exp 1 + m) / (4 * L m)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_L.const_mul_atTop (by norm_num :
      (0 : ℝ) < 4)).const_div_atTop 1)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      have := L_pos hm.le
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      exact div_le_div_of_nonneg_right
        (div_le_one_of_le₀ (le_add_of_nonneg_left (exp_pos 1).le) (by positivity))
        (mul_nonneg (by norm_num) (L_pos hm.le).le)
  unfold scaleSlope
  simpa only [add_zero] using h.const_add 2

/-- Differentiate the remaining time as a function of velocity scale. -/
theorem scaleTime_deriv {m : ℝ} (hm : 0 < m) :
    HasDerivAt scaleTime (-(scaleSlope m * scaleTime m / m)) m := by
  have hl := L_pos hm.le
  have he := add_pos (exp_pos 1) hm
  have hL : HasDerivAt L (1 / (exp 1 + m)) m :=
    ((hasDerivAt_id' m).const_add (exp 1)).log he.ne'
  have h := ((hasDerivAt_id' m).fun_pow 2).fun_mul
    (hL.rpow_const (p := 1 / 4) (.inl hl.ne'))
  have hf : scaleTime = (fun r : ℝ => r ^ 2 * L r ^ (1 / 4 : ℝ))⁻¹ := by
    funext r
    simp only [Pi.inv_apply, scaleTime, D, one_div, sq, mul_assoc]
  rw [hf]
  refine (h.inv (by positivity)).congr_deriv ?_
  rw [rpow_sub_one hl.ne', Pi.inv_apply, scaleSlope]
  norm_num
  field_simp
  ring

/-- Logarithmic slope in the direction from velocity to remaining time. -/
theorem tendsto_logSlope_scaleTime :
    Tendsto (fun m => m * deriv scaleTime m / scaleTime m) atTop (𝓝 (-2)) := by
  refine tendsto_scaleSlope.neg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have := scaleTime_pos hm
  rw [(scaleTime_deriv hm).deriv]
  field_simp

/-- Invert the differential using the continuous inverse of the scale map. -/
theorem M_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt M (-(M s / (scaleSlope (M s) * s))) s := by
  have hm := M_pos s
  have ha := scaleSlope_pos hm
  have h := scaleTime_deriv hm
  rw [scaleTime_M hs] at h
  refine (HasDerivAt.of_local_left_inverse (continuousAt_M hs) h
    (neg_ne_zero.mpr (div_pos (mul_pos ha hs) hm).ne')
    ((eventually_gt_nhds hs).mono fun _ hy => scaleTime_M hy)).congr_deriv ?_
  rw [inv_neg, inv_div]

/-- Logarithmic slope in the direction from remaining time to velocity. -/
theorem tendsto_logSlope_M :
    Tendsto (fun s => s * deriv M s / M s) (𝓝[>] 0) (𝓝 (-(1 / 2))) := by
  rw [one_div]
  refine ((tendsto_scaleSlope.comp tendsto_M).inv₀ two_ne_zero).neg.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  have hm := M_pos s
  have ha := scaleSlope_pos hm
  rw [(M_deriv hp).deriv, Function.comp_apply]
  field_simp

/-- Primitive scale appearing in the spatial Hessian law (1.5). -/
def scaleClock (t : ℝ) : ℝ := √(log (M (1 - t)))

/-- Divergence of the primitive at the focus. -/
theorem tendsto_scaleClock : Tendsto scaleClock (𝓝[<] 1) atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_M_one)

/-- The exact time derivative of √(log M) once M exceeds one. -/
theorem scaleClock_deriv {t : ℝ} (ht : t < 1) (hm : 1 < M (1 - t)) :
    HasDerivAt scaleClock (1 / (2 * (1 - t) * scaleSlope (M (1 - t)) * scaleClock t)) t := by
  have hs := sub_pos.mpr ht
  have hp := M_pos (1 - t)
  have ha := scaleSlope_pos hp
  have hl := log_pos hm
  have h := (M_deriv hs).comp t ((hasDerivAt_id' t).const_sub 1)
  refine ((h.log hp.ne').sqrt hl.ne').congr_deriv ?_
  simp only [Function.comp_apply, scaleClock]
  field_simp

/-- The exact logarithmic scale becomes positive and strictly increasing. -/
theorem scaleClock_regular :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < scaleClock t ∧ 0 < deriv scaleClock t ∧
      HasDerivAt scaleClock (deriv scaleClock t) t := by
  filter_upwards [eventually_mem_nhdsWithin, tendsto_M_one.eventually_gt_atTop 1] with t ht hm
  have hs := sub_pos.mpr (show t < 1 from ht)
  have ha := scaleSlope_pos (M_pos (1 - t))
  have hc : 0 < scaleClock t := sqrt_pos.mpr (log_pos hm)
  rw [(scaleClock_deriv ht hm).deriv]
  exact ⟨hc, by positivity, scaleClock_deriv ht hm⟩

/-- The ratio of H₂* to the derivative of the exact primitive tends to four. -/
theorem tendsto_Hstar_div_scaleClock :
    Tendsto (fun t => Hstar 2 (1 - t) / deriv scaleClock t) (𝓝[<] 1) (𝓝 4) := by
  have h := ((tendsto_scaleSlope.comp tendsto_M_one).const_mul 2).mul
    ((tendsto_L_div_log.comp tendsto_M_one).inv₀ one_ne_zero).sqrt
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, tendsto_M_one.eventually_gt_atTop 1] with t ht hm
  have hs := sub_pos.mpr (show t < 1 from ht)
  have hl := L_pos (M_pos (1 - t)).le
  rw [sqrt_div' _ hl.le, Hstar_two hs,
    (scaleClock_deriv ht hm).deriv, scaleClock]
  field_simp

end Landau.Focusing
