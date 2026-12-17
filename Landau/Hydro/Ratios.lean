module

public import Landau.Hydro.Scale
public import Mathlib.Tactic.Ring

/-!
# Rescaling of the profile weights

In §4.2 and §4.5, (1.4) (`eq:hydro`) and (4.5) (`eq:k`), a velocity
of order M has logarithmic factor asymptotic to `L M`. Here
`tendsto_L_ratio` and `tendsto_D_ratio` work for any scale with a
strictly positive limiting ratio. Both radial and vector versions of
the Japanese bracket are covered.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

private theorem tendsto_L_div_log_of_ratio {α : Type*} {l : Filter α}
    {r m : α → ℝ} {a : ℝ} (ha : 0 < a) (hm : Tendsto m l atTop)
    (hr : Tendsto (fun i => r i / m i) l (𝓝 a)) :
    Tendsto (fun i => L (r i) / Real.log (m i)) l (𝓝 1) := by
  have he : Tendsto (fun i => (Real.exp 1 + r i) / m i) l (𝓝 a) := by
    simpa only [add_div, zero_add] using (hm.const_div_atTop (Real.exp 1)).add hr
  have hd := ((he.log ha.ne').div_atTop (Real.tendsto_log_atTop.comp hm)).add_const 1
  rw [zero_add] at hd
  refine hd.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1, hr.eventually_const_lt ha] with i hi hi'
  have hmi : 0 < m i := zero_lt_one.trans hi
  have hri : 0 < r i := (div_pos_iff_of_pos_right hmi).mp hi'
  rw [Real.log_div (add_pos (Real.exp_pos 1) hri).ne' hmi.ne', Function.comp_apply, sub_div,
    div_self (Real.log_pos hi).ne', sub_add_cancel, L]

/-- The shifted logarithm is asymptotic to the logarithm at infinity. -/
theorem tendsto_L_div_log : Tendsto (fun m => L m / Real.log m) atTop (𝓝 1) := by
  apply tendsto_L_div_log_of_ratio (m := id) (r := id) zero_lt_one tendsto_id
  exact tendsto_const_nhds.congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun m hm => (div_self hm.ne').symm

/-- The logarithm is slowly varying under any asymptotically constant
positive change of scale. -/
theorem tendsto_L_ratio {α : Type*} {l : Filter α} {r m : α → ℝ} {a : ℝ}
    (ha : 0 < a) (hm : Tendsto m l atTop)
    (hr : Tendsto (fun i => r i / m i) l (𝓝 a)) :
    Tendsto (fun i => L (r i) / L (m i)) l (𝓝 1) := by
  have hd := (tendsto_L_div_log_of_ratio ha hm hr).div (tendsto_L_div_log.comp hm) one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1] with i hi
  exact div_div_div_cancel_right₀ (Real.log_pos hi).ne' _ _

/-- The reciprocal width inherits the limiting velocity ratio. -/
theorem tendsto_D_ratio {α : Type*} {l : Filter α} {r m : α → ℝ} {a : ℝ}
    (ha : 0 < a) (hm : Tendsto m l atTop)
    (hr : Tendsto (fun i => r i / m i) l (𝓝 a)) :
    Tendsto (fun i => D (r i) / D (m i)) l (𝓝 a) := by
  have h := hr.mul ((tendsto_L_ratio ha hm hr).rpow_const (p := 1 / 4) (.inl one_ne_zero))
  rw [Real.one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0, hr.eventually_const_lt ha] with i hi hi'
  have hri := (div_pos_iff_of_pos_right hi).mp hi'
  rw [D, D, mul_div_mul_comm, Real.div_rpow (L_pos hri.le).le (L_pos hi.le).le]

/-- Rescaled radial bracket in §4.5, including zero radial parameter. -/
theorem tendsto_sqrt_one_add_sq_mul_div (h : ℝ) :
    Tendsto (fun m : ℝ => Real.sqrt (1 + (m * h) ^ 2) / m) atTop (𝓝 |h|) := by
  have he := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const (h ^ 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have heq : (m⁻¹) ^ 2 + h ^ 2 = (1 + (m * h) ^ 2) / m ^ 2 := by
    field_simp
  rw [heq, Real.sqrt_div' _ (sq_nonneg m), Real.sqrt_sq hm.le]

/-- Rescaled bracket in §4.2. -/
theorem tendsto_bracket_smul_div (z : Vel) :
    Tendsto (fun m : ℝ => bracket (m • z) / m) atTop (𝓝 ‖z‖) := by
  have h := tendsto_sqrt_one_add_sq_mul_div ‖z‖
  rw [abs_of_nonneg (norm_nonneg z)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [bracket, norm_smul, Real.norm_of_nonneg hm.le]

/-- Slow variation along a nonzero velocity ray. -/
theorem tendsto_L_bracket_smul_div {z : Vel} (hz : z ≠ 0) :
    Tendsto (fun m : ℝ => L (bracket (m • z)) / L m) atTop (𝓝 1) :=
  tendsto_L_ratio (norm_pos_iff.mpr hz) tendsto_id (tendsto_bracket_smul_div z)

/-- Rescaling the reciprocal width in the focusing region. -/
theorem tendsto_D_bracket_smul_div {z : Vel} (hz : z ≠ 0) :
    Tendsto (fun m : ℝ => D (bracket (m • z)) / D m) atTop (𝓝 ‖z‖) :=
  tendsto_D_ratio (norm_pos_iff.mpr hz) tendsto_id (tendsto_bracket_smul_div z)

end Landau
