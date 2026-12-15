module

public import BoltzmannBlowup.Fluid.Spectral.VelocityCut
public import BoltzmannBlowup.Fluid.LerayMicro.Fibre

/-!
# Exact quadratic decomposition of the renormalised flux

For Remark 4 after `sec:conclude`, `normalised_eq` separates
the singular linear term from a product of two fluctuations by a
bounded divided difference. The second factor has the projected
fluctuation as its linear approximation. The weighted error and
all its velocity pairings are absolutely integrable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy LerayEntropy.Dynamic
open LerayMicro (difference)
open Averaging (ST)

variable {W : Vel → ℝ} {ε t : ℝ} {F : Gas} {x : Vel}

/-- The divided difference after subtraction of the singular term. -/
def ratio (s : ℝ) := (beta s - 2 * (Real.sqrt s - 1)) / (Real.sqrt s - 1)

/-- The divided difference has linear coefficient one. -/
theorem ratio_linearised : LerayMicro.Linearised ratio 1 := quadratic_linearised

private theorem beta_eq {s : ℝ} (hs : 0 ≤ s) :
    beta s = (Real.sqrt s - 1) * (2 + ratio s) := by
  have hh := Real.sq_sqrt hs
  by_cases h : Real.sqrt s - 1 = 0
  · have hz : s = 1 := by rw [sub_eq_zero.mp h] at hh; linarith
    rw [h,hz,zero_mul]
    norm_num [beta]
  · rw [ratio,mul_add,mul_div_cancel₀ _ h]
    ring

/-- Decomposition before velocity integration, including equilibrium. -/
theorem normalised_eq (hε : 0 < ε) (v : Vel) (hv : 0 ≤ F t x v) :
    Renormalized.normalized beta F t (x,v) / ε ^ 2 =
      fluct ε F t x v * (2 * sqrtM v / ε +
        sqrtM v * ratio (F t x v / M v) / ε) := by
  have hm := M_pos v
  have hq : Real.sqrt (F t x v / M v) = Real.sqrt (F t x v) / sqrtM v :=
    Real.sqrt_div hv _
  simp only [Renormalized.normalized,fluct]
  rw [beta_eq (div_nonneg hv hm.le),hq]
  set q := ratio (F t x v / M v)
  rw [← sqrtM_sq]
  have hp := sqrtM_pos v
  field_simp

/-- Velocity function containing precisely the error supplied by
weighted microscopic convergence for the divided difference. -/
def deviation (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (v : Vel) :=
  W v * difference ratio 1 ε F z.1 z.2 v

/-- Square integrability of the weighted microscopic error on every regular fibre. -/
theorem deviation_mem (hw : Function.HasTemperateGrowth W) (h : Leading.Fiber ε F t x) :
    MemLp (deviation W ε F (t,x)) 2 volume := by
  let G (v : Vel) := W v * (sqrtM v * ratio (F t x v / M v) / ε)
  obtain ⟨B,hB,hb⟩ := ratio_linearised.bound
  have hm : Measurable G :=
    hw.1.continuous.measurable.mul ((continuous_sqrtM.measurable.mul
      (ratio_linearised.meas.comp (h.meas.div continuous_M.measurable))).div_const _)
  have hh : MemLp G 2 volume := by
    refine (size_mono (div_nonneg hB.le h.pos.le) (gaussian_mem hw)
      hm.aestronglyMeasurable ?_).1
    filter_upwards [h.nonneg] with v hv
    unfold G
    rw [abs_mul,abs_div,abs_mul,abs_mul,abs_of_pos h.pos]
    have he := (hb _ (div_nonneg hv (M_pos v).le)).1
    calc
      _ ≤ |W v| * (|sqrtM v| * B / ε) := by gcongr; exact h.pos.le
      _ = _ := by ring
  have he : deviation W ε F (t,x) = G - fun v => W v * P (fluct ε F t x) v := by
    ext v
    simp only [deviation,difference,one_mul,G,Pi.sub_apply,mul_sub]
  rw [he]
  exact hh.sub (projection_mem hw _)

/-- The renormalised moment integrand is absolutely integrable in velocity. -/
theorem moment_int (hw : Function.HasTemperateGrowth W) (h : Leading.Fiber ε F t x) :
    Integrable (fun v => Renormalized.normalized beta F t (x,v) * (W v * cutoff ε v)) := by
  obtain ⟨B,hB,hb⟩ := beta_linearised.bound
  have hi := (integrable_mul_M hw).norm.const_mul B
  refine hi.mono' ?_ ?_
  · exact ((continuous_M.measurable.mul (beta_meas.comp
      (h.meas.div continuous_M.measurable))).mul (hw.1.continuous.measurable.mul
        (cutoff_smooth ε).continuous.measurable)).aestronglyMeasurable
  · filter_upwards [h.nonneg] with v hv
    simp only [Renormalized.normalized,Real.norm_eq_abs,abs_mul,abs_of_nonneg (cutoff_nonneg _ _)]
    have he := (hb _ (div_nonneg hv (M_pos v).le)).1
    calc
      _ ≤ |M v| * B * (|W v| * 1) := by
        have hc := cutoff_nonneg ε v
        gcongr
        exact cutoff_le _ _
      _ = _ := by ring

end BoltzmannBlowup.Fluid.Spectral
