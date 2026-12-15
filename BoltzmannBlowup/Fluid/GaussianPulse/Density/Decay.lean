module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Gaussian on bounded spatial sets before focusing

For each fixed $t<T$ the displacement in `eq:pulse` eventually exceeds
the reciprocal radius on the entire support annulus, uniformly on each
bounded spatial set. This suffices for convergence at all derivative orders.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {T t : ℝ}

/-- Transverse decay dominates the full product weight. -/
theorem profile12_transverse (n : ℕ) (y z : Vel) :
    profile12 n y z ≤ ((1 + ‖transverse z y‖^2)^6)⁻¹ := by
  refine mul_le_of_le_one_right (by positivity) ?_
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))

/-- Discarding both factors leaves a uniform bound of one. -/
theorem profile12_bound (n : ℕ) (y z : Vel) : profile12 n y z ≤ 1 :=
  (profile12_transverse n y z).trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))))

/-- Free transport sends velocities in the support to large Gaussian arguments. -/
theorem eventual_distance (ht : t < T) (R : ℝ) : ∀ᶠ n in atTop,
    ∀ x z : Vel, ‖x‖ ≤ R → speed n / 2 ≤ ‖z‖ →
      sc n 1 ≤ ‖radius n • (sc n 1 • x + clock T t n • z)‖ := by
  have hτ := sub_pos.mpr ht
  have hl : Tendsto (fun n => (T-t) * speed n / 2) atTop atTop :=
    ((tendsto_sc (a := speedPower) (by norm_num [speedPower])).const_mul_atTop hτ).atTop_div_const
      (by norm_num)
  filter_upwards [hl.eventually (eventually_ge_atTop (R+1))] with n hn x z hx hz
  rw [smul_add,smul_smul,smul_smul,radius,clock,← mul_assoc (sc n (-1)),sc_mul,sc_mul]
  norm_num
  let a := (sc n 1 * (T-t)) • z
  have h₁ := norm_sub_le (x + a) x
  rw [add_sub_cancel_left] at h₁
  have h₂ : R + 1 ≤ (T-t) * ‖z‖ := by
    rw [mul_div_assoc] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hz hτ.le)
  have h₃ : ‖x‖ + sc n 1 ≤ ‖a‖ := by
    unfold a
    rw [norm_smul_of_nonneg (mul_pos (sc_pos _ _) hτ).le,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (sc_nonneg _ _))
    rw [mul_add,mul_one]
    exact add_le_add_left (hx.trans (le_mul_of_one_le_left ((norm_nonneg x).trans hx)
      (one_le_sc _ (by norm_num)))) _
  change _ ≤ ‖x + a‖
  linarith only [h₁,h₃]

/-- A pointwise Gaussian majorant on a fixed earlier spatial ball. -/
theorem eventual_exponential (ht : t < T) (R : ℝ) : ∀ᶠ n in atTop,
    ∀ x z : Vel, ‖x‖ ≤ R → speed n / 2 ≤ ‖z‖ →
      Real.exp (-‖radius n • (sc n 1 • x + clock T t n • z)‖^2/2) ≤
        Real.exp (-(sc n 1)) := by
  filter_upwards [eventual_distance ht R,
    (tendsto_sc (a := 1) zero_lt_one).eventually (eventually_ge_atTop 2)] with n hn hs x z hx hz
  exact Real.exp_le_exp.mpr (by nlinarith only [hn x z hx hz,hs])

/-- The exponential absorbs any power arising from spatial differentiation. -/
theorem eventual_decay (C a : ℝ) : ∀ᶠ n in atTop,
    C * sc n a * Real.exp (-(sc n 1)) ≤ radius n := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+1) 1 zero_lt_one).comp
    (tendsto_sc (a := 1) zero_lt_one)).const_mul C
  simp only [Function.comp_def,sc_rpow,one_mul,neg_one_mul,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← mul_le_mul_iff_left₀ (sc_pos n 1),radius,sc_mul,neg_add_cancel,sc_zero,
    mul_right_comm _ (Real.exp _),mul_assoc C,sc_mul,mul_assoc]
  exact hn.le

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
