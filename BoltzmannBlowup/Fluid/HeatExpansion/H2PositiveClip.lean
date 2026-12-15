module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveSlices

/-!
# Projection onto the physical nonnegativity constraint

For §2 (`sec:regular`, `eq:approx`), the physical constraint on a
fluctuation is an explicit lower bound depending on velocity. Subtracting
its projection onto this half-line leaves a nonpositive defect. All
computations in this file are pointwise or on one velocity slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Positive

/-- The lower obstacle on g corresponding to nonnegativity of M + ε√M g. -/
def lower (ε : ℝ) (v : Vel) : ℝ := -sqrtM v / ε

/-- Projection onto the admissible half-line. -/
def clip (ε : ℝ) (v : Vel) (y : ℝ) : ℝ := max y (lower ε v)

/-- The signed defect below the obstacle. -/
def fault (ε : ℝ) (v : Vel) (y : ℝ) : ℝ := y - clip ε v y

/-- Projection of an entire velocity slice. -/
def clipped (ε : ℝ) (f : Vel → ℝ) (v : Vel) : ℝ := clip ε v (f v)

variable {ε : ℝ} {f : Vel → ℝ} {A : ℝ}

/-- The obstacle is nonpositive for positive ε. -/
theorem lower_nonpos (hε : 0 < ε) (v : Vel) : lower ε v ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sqrtM_pos _).le) hε.le

/-- Nonnegative physical density expressed in fluctuation coordinates. -/
theorem physical_iff (hε : 0 < ε) (v : Vel) (y : ℝ) :
    0 ≤ M v + ε * sqrtM v * y ↔ lower ε v ≤ y := by
  rw [lower,div_le_iff₀ hε,← sqrtM_sq,show sqrtM v ^ 2 + ε * sqrtM v * y =
      sqrtM v * (sqrtM v + y * ε) by ring, mul_nonneg_iff_of_pos_left (sqrtM_pos v)]
  constructor <;> intro h <;> linarith

/-- The clipped value gives a nonnegative total distribution. -/
theorem clip_nonneg (hε : 0 < ε) (v : Vel) (y : ℝ) :
    0 ≤ sqrtM v + ε * clip ε v y := by
  have h := (div_le_iff₀ hε).mp (show -sqrtM v / ε ≤ clip ε v y from le_max_right ..)
  linarith

/-- Contact with the obstacle kills the total distribution. -/
theorem clip_contact (hε : 0 < ε) (v : Vel) (y : ℝ) (h : y < lower ε v) :
    sqrtM v + ε * clip ε v y = 0 := by
  rw [clip,max_eq_right h.le,lower,mul_div_cancel₀ _ hε.ne',add_neg_cancel]

/-- Projection cannot enlarge the magnitude. -/
theorem clip_abs (hε : 0 < ε) (v : Vel) (y : ℝ) : |clip ε v y| ≤ |y| := by
  by_cases h : lower ε v ≤ y
  · rw [clip,max_eq_left h]
  · rw [clip,max_eq_right (le_of_not_ge h),abs_of_nonpos (lower_nonpos hε v),
      abs_of_nonpos ((le_of_not_ge h).trans (lower_nonpos hε v))]
    exact neg_le_neg (le_of_not_ge h)

/-- The defect vanishes precisely for admissible values. -/
theorem fault_zero (ε : ℝ) (v : Vel) (y : ℝ) :
    fault ε v y = 0 ↔ lower ε v ≤ y := by
  rw [fault,sub_eq_zero,eq_comm,clip,max_eq_left_iff]

/-- The defect is nonpositive. -/
theorem fault_nonpos (ε : ℝ) (v : Vel) (y : ℝ) : fault ε v y ≤ 0 :=
  sub_nonpos.mpr (le_max_left _ _)

/-- Orthogonal projection onto the half-line minimises distance. -/
theorem fault_le (ε : ℝ) (v : Vel) (y z : ℝ) (hz : lower ε v ≤ z) :
    fault ε v y ^ 2 ≤ (y-z)^2 := by
  by_cases h : lower ε v ≤ y
  · rw [(fault_zero ε v y).mpr h]
    simp [sq_nonneg]
  · rw [fault,clip,max_eq_right (le_of_not_ge h)]
    exact sq_le_sq.mpr (by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),
      abs_of_nonpos (sub_nonpos.mpr ((le_of_not_ge h).trans hz))]; linarith)

/-- Projection preserves measurability. -/
theorem measurable_clipped (hf : Measurable f) (ε : ℝ) : Measurable (clipped ε f) :=
  hf.max (continuous_sqrtM.measurable.neg.div_const _)

/-- Velocity L² control survives clipping. -/
theorem clip_bound (hε : 0 < ε) (hf : SquareBound volume f A) :
    SquareBound volume (clipped ε f) A := by
  refine SquareBound.of_le (measurable_clipped hf.meas _) hf.int (ae_of_all _ fun v => ?_) hf.le
  exact sq_le_sq.mpr (clip_abs hε v _)

end Positive

end BoltzmannBlowup.Fluid.H2
