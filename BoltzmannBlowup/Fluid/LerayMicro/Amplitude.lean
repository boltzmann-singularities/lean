module

public import BoltzmannBlowup.Fluid.LerayMicro.Tightness
public import BoltzmannBlowup.Fluid.LerayMicro.Scaled

/-!
# Relative changes of the square root

For the conservation defects in Remark 4 (`sec:conclude`), large
relative deviations of the fluctuations must be negligible. At each
position the Maxwellian integral of their amplitude is bounded by
one and by ε² times the local energy. Thus a weighted estimate for
the five modes reduces to the preceding concentration estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- Polynomial factor used with Young's inequality for the modes. -/
def shapeCost := ∫ v, shape v ^ 2 * M v

/-- Energy with the amplitude weight. -/
def deviationCost (ε : ℝ) (H : Gas) (p : ST × Vel) :=
  field H p ^ 2 * amplitude ε H p

variable {K ε U C R a : ℝ} {H : Gas} {z : ST}

/-- Positivity of the polynomial moment. -/
theorem shapeCost_nonneg : 0 ≤ shapeCost :=
  integral_nonneg fun v => mul_nonneg (sq_nonneg _) (M_pos v).le

/-- Positivity of the amplitude-weighted energy. -/
theorem deviationCost_nonneg (ε : ℝ) (H : Gas) (p : ST × Vel) :
    0 ≤ deviationCost ε H p := mul_nonneg (sq_nonneg _) (amplitude_mem ..).1

/-- Its upper bound by the original square. -/
theorem deviationCost_le (ε : ℝ) (H : Gas) (p : ST × Vel) :
    deviationCost ε H p ≤ field H p ^ 2 :=
  mul_le_of_le_one_right (sq_nonneg _) (amplitude_mem ..).2

/-- Joint measurability of the amplitude. -/
theorem Control.amplitude_meas (h : Control C H) (ε : ℝ) : Measurable (amplitude ε H) :=
  measurable_const.min (((h.meas.pow_const 2).const_mul _).div
    (continuous_M.measurable.comp measurable_snd))

/-- Local integrability of the weighted energy. -/
theorem Control.deviationCost_int (h : Control C H) (hU : 0 ≤ U) (ε R : ℝ) :
    Integrable (deviationCost ε H) (cylinder U R) := by
  have hm : Measurable (deviationCost ε H) := (h.meas.pow_const _).mul (h.amplitude_meas ε)
  refine ((h.energy hU).int.mono_measure (cylinder_le U R)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (deviationCost_nonneg ..)]
  exact deviationCost_le ..

/-- A Maxwellian-weighted change on one fibre cannot exceed the local high fraction. -/
theorem Control.amplitude_fibre (h : Control C H) (ε : ℝ)
    (hf : MemLp (H z.1 z.2) 2 volume) :
    Integrable (fun v => M v * amplitude ε H (z,v)) ∧
    (∫ v, M v * amplitude ε H (z,v)) ≤ fraction ε 1 H z := by
  have hm : Measurable (fun v => M v * amplitude ε H (z,v)) :=
    continuous_M.measurable.mul ((h.amplitude_meas ε).comp (f := fun v => (z,v)) (by fun_prop))
  have hb (v : Vel) := mul_le_of_le_one_right (M_pos v).le (amplitude_mem ε H (z,v)).2
  have hi : Integrable (fun v => M v * amplitude ε H (z,v)) := by
    refine integrable_M.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (M_pos v).le (amplitude_mem ..).1)]
    exact hb v
  refine ⟨hi,le_min ((integral_mono hi integrable_M hb).trans_eq integral_M) ?_⟩
  refine (integral_mono hi (hf.integrable_sq.const_mul (ε^2))
    (fun v => amplitude_scaled ε H (z,v))).trans_eq ?_
  rw [integral_const_mul,div_one]
  rfl

/-- An arbitrary positive parameter splits the amplitude cost
between the Gaussian moment and the high fraction. -/
theorem amplitude_young (ha : 0 < a) (b : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    2*b*r ≤ a*b^2 + a⁻¹*r := by
  have hh : r^2 ≤ r := by rw [sq]; exact mul_le_of_le_one_right hr.1 hr.2
  field_simp
  linarith only [sq_nonneg (a*b-r),hh]

/-- Estimate the amplitude-weighted energy by the microscopic part and
two explicitly integrable velocity profiles. -/
theorem deviation_pointwise (ha : 0 < a) (ε : ℝ) {p : ST × Vel}
    (hh : MemLp (H p.1.1 p.1.2) 2 volume) :
    deviationCost ε H p ≤ 2 * field (residual H) p ^ 2 + density H p.1 *
      (a * (shape p.2 ^ 2 * M p.2) + a⁻¹ * (M p.2 * amplitude ε H p)) := by
  let b := Spectral.P (H p.1.1 p.1.2) p.2
  have hb : b ^ 2 ≤ density H p.1 * (shape p.2 * M p.2) := by
    rw [← modes_eq]
    exact Spectral.P_pointwise hh p.2
  have he : field H p ^ 2 ≤ 2 * field (residual H) p ^ 2 + 2 * b ^ 2 := by
    change field H p ^ 2 ≤ 2 * (field H p - b) ^ 2 + 2 * b ^ 2
    nlinarith only [sq_nonneg (field H p - 2*b)]
  have hr := amplitude_mem ε H p
  have hd := mul_le_mul_of_nonneg_right (amplitude_young ha (shape p.2) hr)
    (mul_nonneg (density_nonneg H p.1) (M_pos p.2).le)
  refine (mul_le_mul_of_nonneg_right he hr.1).trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_of_le_one_right (by positivity) hr.2) ?_
  linarith only [hd,mul_le_mul_of_nonneg_right hb hr.1]

/-- Integrate the pointwise Young estimate, using the two bounds for
the Maxwellian-weighted amplitude. -/
theorem Control.deviation_fibre (h : Control C H) (ha : 0 < a) (ε : ℝ)
    (hh : MemLp (H z.1 z.2) 2 volume)
    (hi : Integrable (fun v => deviationCost ε H (z,v))) :
    (∫ v, deviationCost ε H (z,v)) ≤ 2 * density (residual H) z +
      (a * shapeCost) * density H z + a⁻¹ * (fraction ε 1 H z * density H z) := by
  have hm := (hh.sub (Spectral.P_memLp (H z.1 z.2))).integrable_sq.const_mul 2
  have ht := (integrable_mul_M (shape_growth.pow 2)).const_mul a
  have hr := h.amplitude_fibre ε hh
  have hv := hr.1.const_mul a⁻¹
  have hx := (ht.add hv).const_mul (density H z)
  refine (integral_mono hi (hm.add hx)
    (fun v => deviation_pointwise (p := (z,v)) ha ε hh)).trans ?_
  rw [integral_add' hm hx,integral_const_mul,integral_const_mul,integral_add' ht hv,
    integral_const_mul,integral_const_mul]
  have he := mul_le_mul_of_nonneg_left hr.2
    (show 0 ≤ a⁻¹ * density H z from mul_nonneg (by positivity) (density_nonneg ..))
  change 2 * density (residual H) z + density H z *
    (a * shapeCost + a⁻¹ * (∫ v, M v * amplitude ε H (z,v))) ≤ _
  linarith only [he]

end BoltzmannBlowup.Fluid.LerayMicro
