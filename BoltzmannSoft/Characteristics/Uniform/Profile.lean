module

public import BoltzmannSoft.Characteristics.Uniform.Radial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The common profile for the two characteristic estimates

In §2.1 (`sec:line`) and Remark 4 (Dimension two), the velocity weight
only depends on the exponent p, with 0 < p < n ≤ 3. The structure
`Parameters` records these inequalities. Its use in `profile` separates
the shift bound (2.3) from assumptions on the angular law.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannSoft.Uniform

/-- The dimension n and the three inequalities on the power of B in §1.2. -/
structure Parameters (n : ℕ) where
  /-- Velocity decay p. -/
  degree : ℝ
  /-- Local integrability at zero relative velocity. -/
  degree_pos : 0 < degree
  /-- The strict upper bound needed for the ball estimate. -/
  degree_lt : degree < n
  /-- The constants below are common to dimensions up to three. -/
  dim_le : (n : ℝ) ≤ 3

open Parameters

variable {n : ℕ}

/-- The Japanese bracket in arbitrary dimension. -/
def bracket (v : Vel n) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Logarithmically corrected profile in (1.2). -/
def profile (k : Parameters n) (v : Vel n) : ℝ :=
  1 / (bracket v ^ degree k * Real.log (Real.exp 1 + bracket v) ^ (9 / 10 : ℝ))

/-- Upper bound from the dimension restrictions. -/
theorem degree_le (k : Parameters n) : degree k ≤ 3 := k.degree_lt.le.trans k.dim_le

/-- The bracket has minimum one. -/
theorem one_le_bracket (v : Vel n) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- Strict positivity of the Japanese bracket. -/
theorem bracket_pos (v : Vel n) : 0 < bracket v := zero_lt_one.trans_le (one_le_bracket v)

/-- A speed is bounded by its bracket. -/
theorem norm_le_bracket (v : Vel n) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The square of the Japanese bracket. -/
theorem bracket_sq (v : Vel n) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The logarithmic weight is at least one. -/
theorem one_le_profile_log (v : Vel n) : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (bracket_pos v).le)

/-- The logarithmic weight stays positive. -/
theorem profile_log_pos (v : Vel n) : 0 < Real.log (Real.exp 1 + bracket v) :=
  zero_lt_one.trans_le (one_le_profile_log v)

/-- Strict positivity of the profile. -/
theorem profile_pos (k : Parameters n) (v : Vel n) : 0 < profile k v :=
  div_pos zero_lt_one (mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _)
    (Real.rpow_pos_of_pos (profile_log_pos v) _))

/-- Uniform upper bound on the profile. -/
theorem profile_le_one (k : Parameters n) (v : Vel n) : profile k v ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (one_le_bracket v) k.degree_pos.le)
    (Real.one_le_rpow (one_le_profile_log v) (by norm_num))) |>.trans (by norm_num)

/-- The velocity profile is Borel measurable. -/
theorem profile_measurable (k : Parameters n) : Measurable (profile k) := by
  unfold profile bracket
  fun_prop

/-- Positivity of the exact radial integral factor. -/
theorem radialCost_pos (n : ℕ) [NeZero n] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < radialCost n a b := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hv : 0 < volume.real (Metric.ball (0 : Vel n) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold radialCost area
  positivity

end BoltzmannSoft.Uniform
