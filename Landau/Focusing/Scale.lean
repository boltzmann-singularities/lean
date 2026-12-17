module

public import Landau.Focusing.Uniform
public import Landau.Singularity.Consequences

/-!
# The intermediate time for the cusp

In the last paragraph of §4.5, (1.6) (`eq:cusp`), the remaining time
is h²√log(1/h). At this time a segment of length h lies entirely in
the region controlled by the Hessian asymptotic. The later evolution
has a negligible effect on the normalised gradient.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology

namespace Landau.Focusing
open Singularity

/-- Remaining time sₕ in the proof of (1.6). -/
def cuspTime (h : ℝ) : ℝ := h ^ 2 * √(log (1 / h))

/-- The scale for the leading term of the radial derivative. -/
def cuspSize (h : ℝ) : ℝ := h * √(log (1 / h))

/-- Sign of the spatial logarithm. -/
theorem log_pos_of_small {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < log (1 / h) :=
  log_pos ((one_lt_div hh.1).mpr hh.2)

/-- Positivity of the remaining time on the relevant side of zero. -/
theorem cuspTime_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < cuspTime h :=
  mul_pos (sq_pos_of_pos hh.1) (sqrt_pos.mpr (log_pos_of_small hh))

/-- Positivity of the normalising factor. -/
theorem cuspSize_pos {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : 0 < cuspSize h :=
  mul_pos hh.1 (sqrt_pos.mpr (log_pos_of_small hh))

/-- The remaining time tends to zero through positive values. -/
theorem tendsto_cuspTime : Tendsto cuspTime (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    unfold cuspTime
    simpa only [sq, mul_assoc, mul_zero] using ht.mul tendsto_cuspScale
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    exact cuspTime_pos hh

/-- Physical time tends to one from the left. -/
theorem tendsto_cuspEndpoint :
    Tendsto (fun h => 1 - cuspTime h) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sub_zero] using (tendsto_cuspTime.mono_right nhdsWithin_le_nhds).const_sub 1
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    exact sub_lt_self _ (cuspTime_pos hh)

/-- The intermediate time contributes twice the spatial logarithm. -/
theorem tendsto_log_cuspTime :
    Tendsto (fun h : ℝ => log (1 / cuspTime h) / log (1 / h)) (𝓝[>] 0) (𝓝 2) := by
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_inv
  have h₂ := (h₁.div_const 2).const_sub 2
  rw [zero_div, sub_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  have hlog := log_pos_of_small hh
  have hroot := sqrt_pos.mpr hlog
  have he : log (1 / cuspTime h) = 2 * log (1 / h) - log (log (1 / h)) / 2 := by
    rw [log_div one_ne_zero (cuspTime_pos hh).ne', log_one, cuspTime,
      log_mul (sq_pos_of_pos hh.1).ne' hroot.ne', log_pow, log_sqrt hlog.le,
      log_div one_ne_zero hh.1.ne', log_one]
    push_cast
    ring
  simp only [Function.comp_apply, id_eq, he]
  field_simp

/-- The velocity logarithm at sₕ is asymptotic to log(1/h). -/
theorem tendsto_log_M_cuspTime :
    Tendsto (fun h : ℝ => log (M (cuspTime h)) / log (1 / h)) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_log_inv_div_log_M.comp tendsto_cuspTime).inv₀ two_ne_zero
  have h' := h.mul tendsto_log_cuspTime
  rw [inv_mul_cancel₀ two_ne_zero] at h'
  refine h'.congr' ?_
  filter_upwards [(tendsto_log_inv.comp tendsto_cuspTime).eventually_gt_atTop 0] with r hr
  rw [Function.comp_apply, inv_div]
  exact div_mul_div_cancel₀ hr.ne'

/-- The scale conversion for the integrated Hessian. -/
theorem tendsto_sqrt_log_cuspTime :
    Tendsto (fun h : ℝ => √(log (M (cuspTime h))) / √(log (1 / h))) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_log_M_cuspTime.sqrt
  rw [sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact sqrt_div' _ (log_pos_of_small hr).le

/-- Exact fourth power of the ratio between h and the spatial focusing scale. -/
theorem scaled_width_fourth {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    (h * D (M (cuspTime h))) ^ 4 = √(L (M (cuspTime h))) / log (1 / h) := by
  have hs := cuspTime_pos hh
  have hlog := log_pos_of_small hh
  have hD : cuspTime h * D (M (cuspTime h)) ^ 2 = L (M (cuspTime h)) ^ (1 / 4 : ℝ) := by
    calc
      _ = cuspTime h * M (cuspTime h) * D (M (cuspTime h)) *
          L (M (cuspTime h)) ^ (1 / 4 : ℝ) := by unfold D; ring
      _ = _ := by rw [M_spec hs, one_mul]
  rw [← Kernel.quarter_sq (M_pos _).le, ← hD, eq_div_iff hlog.ne']
  rw [mul_pow (cuspTime h), show cuspTime h ^ 2 = h ^ 4 * log (1 / h) by
    rw [cuspTime, mul_pow, sq_sqrt hlog.le]; ring]
  ring

/-- hD(M(sₕ)) tends to zero, as required for uniformity along the segment. -/
theorem tendsto_scaled_width :
    Tendsto (fun h : ℝ => h * D (M (cuspTime h))) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := (tendsto_L_M_div_log_inv.comp tendsto_cuspTime).mul tendsto_log_cuspTime
  have h₂ : Tendsto (fun h : ℝ => L (M (cuspTime h)) / log (1 / h)) (𝓝[>] 0) (𝓝 1) := by
    rw [div_mul_cancel₀ _ two_ne_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [(tendsto_log_inv.comp tendsto_cuspTime).eventually_gt_atTop 0] with r hr
    exact div_mul_div_cancel₀ hr.ne'
  have h₃ := h₂.sqrt.div_atTop (tendsto_sqrt_atTop.comp tendsto_log_inv)
  have h₄ := h₃.sqrt.sqrt
  rw [sqrt_zero, sqrt_zero] at h₄
  refine h₄.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hpos := log_pos_of_small hr
  have hp := mul_pos hr.1 (D_pos (M_pos (cuspTime r)))
  rw [Function.comp_apply, sqrt_div' _ hpos.le, ← div_mul_eq_div_div, ← sq, sq_sqrt hpos.le,
    ← scaled_width_fourth hr, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt_sq (sq_nonneg _),
    sqrt_sq hp.le]

/-- The error from the last sₕ units of time is negligible in the cusp law. -/
theorem tendsto_sqrt_cuspTime_div :
    Tendsto (fun h : ℝ => √(cuspTime h) / cuspSize h) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_inv)).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hl := sqrt_pos.mpr (log_pos_of_small hr)
  have hp := hr.1
  simp only [Pi.inv_apply, Function.comp_apply, cuspTime, cuspSize, sqrt_mul (sq_nonneg _), sqrt_sq hp.le]
  rw [mul_div_mul_left _ _ hp.ne']
  field_simp
  exact (sq_sqrt hl.le).symm

end Landau.Focusing
