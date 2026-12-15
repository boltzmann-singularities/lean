module

public import BoltzmannBlowup.Regularity.Weights

/-!
# Comparison of the velocity bracket with the norm

The ordered gain estimates of §4 (`eq:plane`) and polynomial weights for
finite truncations in §5.2 (`eq:control`) use these upper and lower bounds
for the velocity bracket.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Regular

/-- The velocity bracket is at least one. -/
theorem bracket_one (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The velocity norm is bounded by the bracket. -/
theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The bracket is bounded by one plus the norm. -/
theorem bracket_le_norm (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  nlinarith only [bracket_sq v,bracket_pos v,norm_nonneg v]

end BoltzmannBlowup.Regular
