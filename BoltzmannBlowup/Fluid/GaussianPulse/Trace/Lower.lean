module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Kernel

/-!
# Lower estimates for the two flight regimes

On the fixed transverse patch of `eq:pulse` the normalized velocity
cutoff is one. Before the Gaussian window opens the exponential is
at least exp(−9). In the algebraic tail the skewed axial factor
still has a fixed lower bound after multiplication by A²⁴.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

/-- A common lower constant on the two active windows. -/
def patchConstant : ℝ := Real.exp (-9) * ((25:ℝ)^12)⁻¹

/-- The patch contributes a strictly positive fraction of the shell. -/
theorem patchConstant_pos : 0 < patchConstant := by unfold patchConstant;positivity

variable {A G : ℝ} {w : Vel}

private theorem exp_floor (hg : G ∈ Icc (0:ℝ) 1) (hw : w ∈ transverseSet) :
    Real.exp (-9) ≤ Real.exp (-(G * ‖w‖)^2) := by
  have hh : G * ‖w‖ ≤ 3 :=
    (mul_le_of_le_one_left (norm_nonneg _) hg.2).trans hw.2.1
  apply Real.exp_le_exp.mpr
  exact neg_le_neg ((pow_le_pow_left₀ (mul_nonneg hg.1 (norm_nonneg _)) hh 2).trans
    (by norm_num))

/-- A positive fraction remains as long as the travel is no larger
than the axial width. -/
theorem center_short (ha : A ∈ Icc (0:ℝ) 1) (hg : G ∈ Icc (0:ℝ) 1)
    (hw : w ∈ transverseSet) : patchConstant ≤ center A G w := by
  have hh : A * ‖w‖ ≤ 3 :=
    (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hw.2.1
  have hh' : 1 + (A * ‖w‖)^2 ≤ 25 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg ha.1 (norm_nonneg _)) hh 2]
  rw [center,ζ_one hw.1 hw.2.1,one_mul,patchConstant]
  exact mul_le_mul (exp_floor hg hw)
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh' _))
    (by positivity) (by positivity)

private theorem axial_floor (ha : 1/4 ≤ A) (hw : w ∈ transverseSet) :
    ((25:ℝ)^12)⁻¹ ≤ A^24 * ((1 + (A * ‖w‖)^2)^12)⁻¹ := by
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha
  have h : 1 + (A * ‖w‖)^2 ≤ 25 * A^2 := by
    have hb := pow_le_pow_left₀ (norm_nonneg w) hw.2.1 2
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg A),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) ha 2]
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm (A^24)]
  refine (pow_le_pow_left₀ (by positivity) h 12).trans_eq ?_
  rw [mul_pow,← pow_mul]

/-- In the long-flight regime the axial cost is exactly the inverse
twenty-fourth power up to fixed multiplicative constants. -/
theorem center_long (ha : 1/4 ≤ A) (hg : G ∈ Icc (0:ℝ) 1)
    (hw : w ∈ transverseSet) : patchConstant ≤ A^24 * center A G w := by
  rw [center,ζ_one hw.1 hw.2.1,one_mul,mul_left_comm,patchConstant]
  exact mul_le_mul (exp_floor hg hw) (axial_floor ha hw) (by positivity) (by positivity)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
