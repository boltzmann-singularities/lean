module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Basic

/-!
# Two scales in the central velocity kernel

At the origin, the normalized correction of `eq:pulse` is the product
of a compact velocity cutoff, a Gaussian on the longer flight scale,
and an inverse bracket of order twenty-four on the shorter scale.
The same positive lower constant is used before and after multiplying
by the twenty-fourth power of the axial flight ratio.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

open Paired

/-- Dimensionless kernel at the spatial origin. -/
def center (A G : ℝ) (w : Vel) : ℝ :=
  ζ ‖w‖ * (Real.exp (-(G * ‖w‖)^2) * ((1+(A * ‖w‖)^2)^12)⁻¹)

/-- The two ratios in the normalized integrand have the exact powers
of the dyadic scale appearing in the subsequent series estimates. -/
theorem kernel_center (T τ : ℝ) (n : ℕ) (w : Vel) :
    kernel n (clock T (T-τ) n * speed n) 0 w =
      center (ratio axialPower τ n) (ratio velocityPower τ n) w := by
  have ha : clock T (T-τ) n * speed n * ‖w‖ / axialScale n = ratio axialPower τ n * ‖w‖ := by
    rw [clock,sub_sub_cancel,speed,axialScale,mul_comm (sc n _),mul_assoc τ,
      mul_div_right_comm,mul_div_assoc,sc_mul,sc_div,ratio,axialPower]
  have hg : radius n * axialScale n * (ratio axialPower τ n * ‖w‖) =
      ratio velocityPower τ n * ‖w‖ := by
    rw [radius,axialScale,ratio,ratio,← mul_assoc,mul_left_comm,sc_mul,sc_mul,
      show -1 + β + axialPower = velocityPower by unfold axialPower velocityPower;ring]
  rw [Gap.at_center,line,factor,Real.norm_eq_abs,sq_abs,ha,← mul_pow,hg,center]

/-- The kernel is nonnegative at all speeds and positions. -/
theorem center_nonneg (A G : ℝ) (w : Vel) : 0 ≤ center A G w :=
  mul_nonneg (ζ_nonneg _) (by positivity)

/-- The velocity support is contained in the fixed normalized annulus. -/
theorem center_range {A G : ℝ} {w : Vel} (h : center A G w ≠ 0) : 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 := by
  obtain ⟨hl,hu⟩ := ζ_range (norm_nonneg w) (left_ne_zero_of_mul h)
  constructor <;> linarith

/-- Uniform estimate without using either flight factor. -/
theorem center_le_one (A G : ℝ) (w : Vel) : center A G w ≤ 1 := by
  unfold center
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (G * ‖w‖)))
  have ha : ((1 + (A * ‖w‖)^2)^12)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  exact (mul_le_of_le_one_right (ζ_nonneg _)
    ((mul_le_of_le_one_right (Real.exp_pos _).le ha).trans he)).trans (ζ_le_one _)

private theorem tilt {A r : ℝ} (ha : 0 ≤ A) (hr : 1/2 ≤ r) :
    A^24 * ((1 + (A*r)^2)^12)⁻¹ ≤ 2^24 := by
  have he : A ≤ 2 * (A*r) := by nlinarith only [ha,hr]
  have hb := pow_le_pow_left₀ ha he 24
  rw [mul_pow,show 24 = 2*12 by decide,pow_mul (A*r)] at hb
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _) (by positivity))

/-- Algebraic upper estimate retaining the full Gaussian. -/
theorem center_axial {A : ℝ} (ha : 0 ≤ A) (G : ℝ) (w : Vel) :
    A^24 * center A G w ≤ 2^24 * Real.exp (-(G * ‖w‖)^2) := by
  by_cases hw : center A G w = 0
  · rw [hw,mul_zero]
    positivity
  have h := tilt ha (center_range hw).1
  rw [center,mul_left_comm]
  refine (mul_le_of_le_one_left (by positivity) (ζ_le_one _)).trans ?_
  rw [mul_comm (Real.exp _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- Cost of absorbing a fixed even power into the Gaussian. -/
def gaussianCost (k : ℕ) : ℝ := 2 ^ (2*k) * k.factorial

/-- Positivity of the Gaussian cost. -/
theorem gaussianCost_pos (k : ℕ) : 0 < gaussianCost k := by
  have hk := k.factorial_pos
  unfold gaussianCost
  positivity

private theorem gaussian_decay {G r : ℝ} (hg : 0 ≤ G) (hr : 1/2 ≤ r) (k : ℕ) :
    G^(2*k) * Real.exp (-(G*r)^2) ≤ gaussianCost k := by
  have h := Real.pow_div_factorial_le_exp ((G*r)^2) (sq_nonneg _) k
  have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hk] at h
  have he : G ≤ 2 * (G*r) := by nlinarith only [hg,hr]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  refine (pow_le_pow_left₀ hg he _).trans ?_
  rw [mul_pow,pow_mul (G*r),gaussianCost,mul_assoc,mul_comm (k.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Beyond the longer flight window the Gaussian absorbs any even power. -/
theorem center_far {A G : ℝ} (ha : 0 ≤ A) (hg : 0 ≤ G) (w : Vel) (k : ℕ) :
    G^(2*k) * (A^24 * center A G w) ≤ 2^24 * gaussianCost k := by
  by_cases hw : center A G w = 0
  · rw [hw,mul_zero,mul_zero]
    exact mul_nonneg (by norm_num) (gaussianCost_pos k).le
  refine (mul_le_mul_of_nonneg_left (center_axial ha G w)
    (pow_nonneg hg (2*k))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gaussian_decay hg (center_range hw).1 k) (by positivity)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
