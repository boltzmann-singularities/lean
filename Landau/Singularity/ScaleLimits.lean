module

public import Landau.Hydro.Ratios
public import Landau.Kernel.Sizes
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring

/-!
# Time scales for the singular derivatives

In §4.5, `eq:Hj`–`eq:k`, the leading derivative costs H₂*. The
lemmas here compare it to all milder remainders of the form
Λᵏ s⁻ᵃ for a < 1. The relation between the remaining time and M
provides the factor of two inside the square root in the primitive
`hessianClock`. This avoids differentiating the inverse scale M.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology

namespace Landau.Singularity

/-- The unshifted logarithm of the inverse time diverges. -/
theorem tendsto_log_inv : Tendsto (fun s : ℝ => log (1 / s)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- The shifted logarithm of the inverse time diverges. -/
theorem tendsto_Lambda : Tendsto Lambda (𝓝[>] 0) atTop := by
  unfold Lambda
  simp only [div_eq_mul_inv]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (exp_pos 1))

/-- A positive power of remaining time beats every fixed power of Λ. -/
theorem tendsto_Lambda_pow_mul_rpow (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => Lambda s ^ k * s ^ a) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun s : ℝ => exp 1 / s) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (exp_pos 1)
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero.comp hx).mul_const
    (exp 1 ^ a)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  rw [Function.comp_apply, rpow_natCast, div_rpow (exp_pos _).le hp.le, Lambda]
  field_simp

/-- Spatial derivative gains from taking one fewer derivative on the profile. -/
theorem tendsto_Hstar_one_div_two :
    Tendsto (fun s => Hstar 1 s / Hstar 2 s) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_D.comp tendsto_M).inv_tendsto_atTop.congr fun s => ?_
  have h := Hstar_pos 1 s
  rw [show Hstar 2 s = D (M s) * Hstar 1 s from Hstar_succ 1 s,
    div_mul_eq_div_div_swap, div_self h.ne', one_div]
  rfl

/-- All the error rates in §4.5 are negligible on the scale of H₂*. -/
theorem tendsto_Lambda_pow_mul_rpow_div_Hstar (k : ℕ) {a : ℝ} (ha : a < 1) :
    Tendsto (fun s : ℝ => Lambda s ^ k * s ^ (-a) / Hstar 2 s) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_Lambda_pow_mul_rpow (k + 1) (sub_pos.mpr ha)).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    have h₁ := zero_lt_one.trans_le (Kernel.one_le_Lambda hs)
    have h₂ := Hstar_pos 2 s
    have h₃ := hs.1
    positivity
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    have h₁ := zero_lt_one.trans_le (Kernel.one_le_Lambda hs)
    have h₂ := one_le_L (M_pos s).le
    have h₃ := hs.1
    have h₄ : √(L (M s)) ≤ 2 * Lambda s :=
      (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h₂, by nlinarith⟩ :
        √(L (M s)) ≤ L (M s)).trans (Kernel.L_M_le hs)
    rw [Hstar_two hs.1, one_div, div_inv_eq_mul, mul_assoc, ← mul_assoc (s ^ (-a)), ← rpow_add_one hs.1.ne',
      neg_add_eq_sub, pow_succ]
    convert mul_le_mul_of_nonneg_left h₄
      (show 0 ≤ Lambda s ^ k * s ^ (1 - a) by positivity) using 1 <;> ring

/-- H₂* dominates each fixed logarithmic power. -/
theorem tendsto_Lambda_pow_div_Hstar (k : ℕ) :
    Tendsto (fun s : ℝ => Lambda s ^ k / Hstar 2 s) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_Lambda_pow_mul_rpow_div_Hstar k (a := 0) zero_lt_one

/-- H₂* diverges on approach to focusing. -/
theorem tendsto_Hstar_two : Tendsto (Hstar 2) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun s : ℝ => (Hstar 2 s)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun s => inv_pos.mpr (Hstar_pos 2 s)⟩
    simpa only [pow_zero, one_div] using tendsto_Lambda_pow_div_Hstar 0
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp h

/-- The exact logarithmic relationship between M and the remaining time. -/
theorem log_scale_eq {s : ℝ} (hs : 0 < s) :
    log (1 / s) = 2 * log (M s) + (1 / 4) * log (L (M s)) := by
  have hm := M_pos s
  have hl := L_pos hm.le
  have he : 1 / s = M s * D (M s) := (div_eq_iff hs.ne').mpr (by
    rw [← M_spec hs]
    ring)
  rw [he, log_mul hm.ne' (D_pos hm).ne', D, log_mul hm.ne' (by positivity), log_rpow hl]
  ring

/-- The time logarithm is asymptotic to twice the velocity logarithm. -/
theorem tendsto_log_inv_div_log_M :
    Tendsto (fun s : ℝ => log (1 / s) / log (M s)) (𝓝[>] 0) (𝓝 2) := by
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_L.comp tendsto_M)
  have h₂ := tendsto_L_div_log.comp tendsto_M
  have h₃ := ((h₁.mul h₂).const_mul (1 / 4)).const_add 2
  rw [zero_mul, mul_zero, add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, tendsto_M.eventually_gt_atTop 1] with s hs hm
  have hl := L_pos (M_pos s).le
  simp only [Function.comp_apply, id_eq, log_scale_eq hs]
  have hp := log_pos hm
  field_simp

/-- Evaluating the slowly varying logarithm on the velocity scale. -/
theorem tendsto_L_M_div_log_inv :
    Tendsto (fun s : ℝ => L (M s) / log (1 / s)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (tendsto_L_div_log.comp tendsto_M).div tendsto_log_inv_div_log_M two_ne_zero
  refine h.congr' ?_
  filter_upwards [tendsto_M.eventually_gt_atTop 1] with s hm
  exact div_div_div_cancel_right₀ (log_pos hm).ne' _ _

/-- A convenient primitive scale for the space Hessian. -/
def hessianClock (t : ℝ) : ℝ := √(log (1 / (1 - t)) / 2)

/-- Positivity of the primitive in the interior of the time interval. -/
theorem hessianClock_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < hessianClock t :=
  sqrt_pos.mpr (div_pos (log_pos ((one_lt_div (sub_pos.mpr ht.2)).mpr (by linarith [ht.1])))
    zero_lt_two)

/-- The derivative of the primitive is simple in terms of the primitive itself. -/
theorem hessianClock_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt hessianClock (1 / (4 * (1 - t) * hessianClock t)) t := by
  have hs := sub_pos.mpr ht.2
  have hl : 0 < log (1 / (1-t)) := log_pos ((one_lt_div hs).mpr (by linarith [ht.1]))
  have hh := hessianClock_pos ht
  have he : hessianClock = fun r => √(-log (1 - r) / 2) := by
    funext r
    rw [hessianClock, one_div, log_inv]
  rw [he]
  have hp : 0 < -log (1 - t) / 2 := by
    rw [one_div, log_inv] at hl
    positivity
  refine (((((hasDerivAt_id' t).const_sub 1).log hs.ne').neg.div_const 2).sqrt hp.ne').congr_deriv ?_
  rw [he] at hh
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- Divergence of the primitive in physical time. -/
theorem tendsto_hessianClock : Tendsto hessianClock (𝓝[<] 1) atTop :=
  tendsto_sqrt_atTop.comp ((tendsto_log_inv.comp tendsto_remaining_time).atTop_div_const
    zero_lt_two)

/-- Conversion of the primitive scale back to the scale in (1.5). -/
theorem tendsto_hessianClock_div_sqrt_log_M :
    Tendsto (fun t => hessianClock t / √(log (M (1 - t)))) (𝓝[<] 1) (𝓝 1) := by
  have h := ((tendsto_log_inv_div_log_M.comp tendsto_remaining_time).div_const 2).sqrt
  rw [div_self two_ne_zero, sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_M_one.eventually_gt_atTop 1] with t ht
  rw [Function.comp_apply, div_right_comm, Real.sqrt_div' _ (log_pos ht).le]
  rfl

/-- This ratio yields the factor four when integrating the leading Hessian term. -/
theorem tendsto_Hstar_mul_clock :
    Tendsto (fun t => Hstar 2 (1 - t) * (4 * (1 - t) * hessianClock t))
      (𝓝[<] 1) (𝓝 4) := by
  have h := (((tendsto_L_M_div_log_inv.comp tendsto_remaining_time).inv₀
    (by norm_num : (1 / 2 : ℝ) ≠ 0)).div_const 2).sqrt.const_mul 4
  rw [show (4:ℝ) * √((1 / 2)⁻¹ / 2) = 4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hs := sub_pos.mpr (show t < 1 from ht)
  have hl := L_pos (M_pos (1 - t)).le
  rw [Function.comp_apply, inv_div, div_right_comm, Real.sqrt_div' _ hl.le, Hstar_two hs,
    hessianClock]
  field_simp

end Landau.Singularity
