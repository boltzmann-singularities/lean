module

public import BoltzmannBlowup.Fluid.Gain.Weights
public import BoltzmannBlowup.Fluid.Gain.Estimates

/-!
# Velocity-dependent spatial increments

We prove the spatial derivative bounds in `eq:control` by estimating
finite differences before passing to the derivative. At fixed velocity,
an increment smaller than the width of the narrow packet leaves its
weight comparable. For larger increments we can pay for one derivative
directly from the bound on the solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T t : ℝ} {x y v : Vel}

/-- The tail B′ in the spatial derivative estimate. -/
def tail (v : Vel) := bracket v ^ (-(7:ℝ)/2)

/-- The weight N_q + B′ controlling one spatial derivative. -/
def weight (ε T t : ℝ) (x v : Vel) := narrow ε T decayQ t x v + tail v

/-- The derivative tail is strictly positive. -/
theorem tail_pos (v : Vel) : 0 < tail v :=
  Real.rpow_pos_of_pos (bracket_pos _) _

/-- The tail is smaller than the combined weight. -/
theorem tail_le (ε T t : ℝ) (x v : Vel) : tail v ≤ weight ε T t x v :=
  le_add_of_nonneg_left (narrow_pos _ _ _ _ _ _).le

/-- Positivity of the spatial derivative weight. -/
theorem weight_pos (ε T t : ℝ) (x v : Vel) : 0 < weight ε T t x v :=
  (tail_pos _).trans_le (tail_le _ _ _ _ _)

/-- Measurability of the spatial derivative weight. -/
theorem weight_measurable (ε T t : ℝ) (x : Vel) : Measurable (weight ε T t x) :=
  (measurable_narrow _ _ _ _ _).add (by unfold tail bracket; fun_prop)

/-- The derivative weight is transported. -/
theorem weight_flight (ε T t s : ℝ) (x v : Vel) :
    weight ε T s (freeX ε (s - t) x v) v = weight ε T t x v := by
  rw [weight, narrow_flight, weight]

/-- The derivative weight has a global inverse-power bound. -/
theorem weight_le (ε T t : ℝ) (x v : Vel) : weight ε T t x v ≤ 2 * bracket v ^ (-decayQ) := by
  rw [weight, tail, two_mul, neg_div]
  exact add_le_add (narrow_le _ _ _ _ _ _) (decay_mono (by norm_num [decayQ]) v)

/-- Changing from the solution weight to the derivative weight pays the inverse width. -/
theorem width_le (ε T t : ℝ) (x v : Vel) :
    bracket v ^ transportB * envelope ε T t x v ≤ weight ε T t x v := by
  have h := bracket_pos v
  unfold envelope weight narrow tail
  rw [mul_add, ← mul_assoc, ← Real.rpow_add h, ← Real.rpow_add h]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (bracket_one _) (by norm_num [transportB, decayQ, decayP]))
    (Real.rpow_nonneg (bracket_pos _).le _))
    (Real.rpow_le_rpow_of_exponent_le (bracket_one _) (by norm_num [transportB]))

/-- The derivative weight contains the original solution weight. -/
theorem envelope_le_weight (ε T t : ℝ) (x v : Vel) :
    envelope ε T t x v ≤ weight ε T t x v :=
  (le_mul_of_one_le_left (Gain.envelope_pos _ _ _ _ _).le
    (Real.one_le_rpow (bracket_one v) transportB_pos.le)).trans (width_le _ _ _ _ _)

/-- A large displacement controls the undifferentiated envelope. -/
theorem envelope_le_displacement (h : 1 ≤ bracket v ^ transportB * ‖y-x‖) :
    envelope ε T t x v ≤ ‖y-x‖ * weight ε T t x v := by
  refine (le_mul_of_one_le_left (Gain.envelope_pos _ _ _ _ _).le h).trans ?_
  rw [mul_comm _ ‖y-x‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (width_le _ _ _ _ _) (norm_nonneg _)

/-- Local comparison when the displacement is at most one transported width. -/
theorem weight_shift (h : bracket v ^ transportB * ‖y-x‖ ≤ 1) :
    weight ε T t y v ≤ 256 * weight ε T t x v := by
  let a := fun z => (bracket v ^ transportB) • Y ε T t z v
  have he : ‖a y - a x‖ ≤ 1 := by
    unfold a Y freeX
    rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)]
    exact h
  have hle : bracket (a x) ≤ 2 * bracket (a y) := by
    linarith only [he, bracket_triangle (a x) (a y), bracket_one (a y)]
  have hpow := decay_compare (bracket_pos _) (bracket_pos _) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) ≤ 8) hle
  rw [show (2:ℝ) ^ (8:ℝ) = 256 by norm_num] at hpow
  rw [weight, weight, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (tail_pos _).le (by norm_num))
  unfold narrow
  exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (bracket_pos v).le (-decayQ))).trans_eq
    (mul_left_comm _ _ _)

end BoltzmannBlowup.Fluid.Perturb
