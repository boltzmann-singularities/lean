module

public import BoltzmannBlowup.Fluid.LerayEntropy.Dynamic

/-!
# Velocity cutoff estimates

In Remark 4, `sec:conclude`, an eighth polynomial moment controls
the error from the Gaussian velocity tails.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Dynamic

open Energy Expansion Averaging LerayAveraging

variable {ε : ℝ}

/-- Positive reciprocal radius. -/
theorem scale_pos (hε : 0 < ε) : 0 < scale ε :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hε)

/-- Square of the reciprocal radius. -/
theorem scale_sq (_hε : 0 ≤ ε) : scale ε ^ 2 = Real.sqrt ε :=
  Real.sq_sqrt (Real.sqrt_nonneg ε)

/-- Fourth power of the reciprocal radius. -/
theorem scale_four (hε : 0 ≤ ε) : scale ε ^ 4 = ε := by
  rw [show 4 = 2 * 2 from rfl,pow_mul,scale_sq hε,Real.sq_sqrt hε]

/-- Smooth velocity cutoff. -/
theorem cutoff_smooth (ε : ℝ) : ContDiff ℝ ∞ (cutoff ε) :=
  unitCut.contDiff.comp (show ContDiff ℝ ∞ (fun v : Vel => scale ε • v) by fun_prop)

/-- The cutoff has compact support at each positive scale. -/
theorem cutoff_compact (hε : 0 < ε) : HasCompactSupport (cutoff ε) :=
  unitCut.hasCompactSupport.comp_smul (scale_pos hε).ne'

/-- The cutoff is nonnegative. -/
theorem cutoff_nonneg (ε : ℝ) (v : Vel) : 0 ≤ cutoff ε v := unitCut.nonneg

/-- The cutoff is bounded by one. -/
theorem cutoff_le (ε : ℝ) (v : Vel) : cutoff ε v ≤ 1 := unitCut.le_one

/-- The cutoff vanishes beyond twice its inner radius. -/
theorem cutoff_support {v : Vel} (h : cutoff ε v ≠ 0) : scale ε * ‖v‖ ≤ 2 := by
  rw [cutoff,← Function.mem_support,unitCut.support_eq,Metric.mem_ball,
    dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ scale ε from
      Real.sqrt_nonneg _)] at h
  exact h.le

/-- The truncation error gains two powers of the Knudsen number at the cost
of eight powers of velocity. -/
theorem cutoff_error (hε : 0 ≤ ε) (v : Vel) :
    |1 - cutoff ε v| ≤ ε^2 * ‖v‖^8 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cutoff_le _ _))]
  rcases le_total (scale ε * ‖v‖) 1 with h | h
  · have he : cutoff ε v = 1 := unitCut.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ scale ε from Real.sqrt_nonneg _)]
      exact h)
    rw [he,sub_self]
    positivity
  · have hb := one_le_pow₀ (n := 8) h
    rw [mul_pow,show scale ε ^ 8 = ε^2 by
      rw [show 8 = 4 * 2 from rfl,pow_mul,scale_four hε]] at hb
    exact (sub_le_self _ (cutoff_nonneg _ _)).trans hb

/-- Uniform smallness of the truncated invariants when multiplied by ε. -/
theorem cutoff_scaled {W : Vel → ℝ} (hW : W = energy ∨ ∃ j, W = coord j)
    (hε : 0 < ε) (he : ε ≤ 1) (v : Vel) :
    ε * |W v * cutoff ε v| ≤ 4 * Real.sqrt ε := by
  by_cases hc : cutoff ε v = 0
  · rw [hc,mul_zero,abs_zero,mul_zero]
    positivity
  have hs := scale_pos hε
  have hu := cutoff_support hc
  have hp : scale ε ^ 2 * |W v| ≤ 4 := by
    rcases hW with rfl | ⟨j,rfl⟩
    · rw [energy,abs_of_nonneg (by positivity)]
      have hh := pow_le_pow_left₀ (by positivity) hu 2
      rw [mul_pow] at hh
      linarith
    · have h₁ : scale ε ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr he)
      have h₂ : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
      refine (mul_le_mul (show scale ε ^ 2 ≤ scale ε by nlinarith)
        h₂ (abs_nonneg _) hs.le).trans ?_
      exact hu.trans (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg ε)
  rw [← mul_assoc,scale_sq hε.le,Real.mul_self_sqrt hε.le,mul_comm _ (4:ℝ)] at hb
  rw [abs_mul,abs_of_nonneg (cutoff_nonneg _ _),← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) (cutoff_le _ _)).trans hb

end BoltzmannBlowup.Fluid.LerayEntropy.Dynamic
