module

public import BoltzmannBlowup.Fluid.Basic

/-!
# Lower Gaussians with variable temperature

A temperature below one in §2 can give a lower tail smaller than every
positive multiple of M. The bound in `eq:background` is recorded with a
single positive parameter. Decreasing it weakens both the amplitude and
the exponential, so attenuation along characteristics preserves the form.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- A Gaussian with an extra quadratic exponential factor. -/
def thermalTail (c : ℝ) (v : Vel) := M v * Real.exp (-(‖v‖^2 / c))

/-- Positivity in every velocity direction. -/
theorem thermalTail_pos (c : ℝ) (v : Vel) : 0 < thermalTail c v := by
  unfold thermalTail M
  positivity

/-- The temperature correction leaves the value at zero unchanged. -/
theorem thermalTail_zero (c : ℝ) : thermalTail c 0 = M 0 := by
  simp [thermalTail]

/-- Comparison with the homogeneous equilibrium. -/
theorem thermalTail_le {c : ℝ} (hc : 0 < c) (v : Vel) : thermalTail c v ≤ M v := by
  refine mul_le_of_le_one_right (by unfold M; positivity) ?_
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- Smaller parameters give thinner Gaussian tails. -/
theorem thermalTail_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : Vel) :
    thermalTail a v ≤ thermalTail b v :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (sq_nonneg ‖v‖) ha hab))) (by unfold M; positivity)

end BoltzmannBlowup.Fluid
