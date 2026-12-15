module

public import BoltzmannBlowup.Fluid.Energy.SourceBound
public import Mathlib.Tactic.GCongr

/-!
# Constants in the energy bootstrap

For `eq:approx` the coefficient in the exponential bound must depend on
the main comparison profile alone. `microSize_le` separates the growth
coefficient `wordRate` from the source contribution `defect`, with the
smallness of the error used only to bound the quadratic term in the
squared energy.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowup.Fluid.Energy

/-- Residual contribution to the squared error. -/
def defect (ε V W : ℝ) : ℝ := ε ^ 2 * (V + V ^ 2) + W

/-- Growth coefficient for one spatial derivative before summation. -/
def wordRate (U : ℝ) : ℝ :=
  (1 + 2 * productConstant + 8 * productConstant * count * U) +
    (2 + 2 * productConstant * count ^ 2)

/-- The discount applied to the whole sum of squares. -/
def growth (U : ℝ) : ℝ := count * wordRate U

variable {ε U V W X Y : ℝ}

/-- Sign of the residual contribution. -/
theorem defect_nonneg (ε : ℝ) (hV : 0 ≤ V) (hW : 0 ≤ W) : 0 ≤ defect ε V W := by
  unfold defect
  positivity

/-- Positivity of each separate coefficient. -/
theorem wordRate_pos (hU : 0 ≤ U) : 0 < wordRate U := by
  have hP := productConstant_pos
  have hn := zero_lt_one.trans_le one_le_count
  unfold wordRate
  positivity

/-- The common discount rate is positive. -/
theorem growth_pos (hU : 0 ≤ U) : 0 < growth U :=
  mul_pos (zero_lt_one.trans_le one_le_count) (wordRate_pos hU)

/-- Monotonicity in the current energy, used to justify the time integrals. -/
theorem microSize_mono (ε V : ℝ) (hU : 0 ≤ U) (hX : 0 ≤ X) (h : X ≤ Y) :
    microSize ε U V X ≤ microSize ε U V Y := by
  have hP := productConstant_pos
  have hn := zero_lt_one.trans_le one_le_count
  have hY := hX.trans h
  unfold microSize
  gcongr

/-- Reduction to a linear inequality while the squared energy is at most
one. No smallness is required of the auxiliary profile bounds. -/
theorem microSize_le (ε : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hX : 0 ≤ X) (h : X ≤ 1) :
    microSize ε U V X / 2 + (X + W) ≤ wordRate U * (X + defect ε V W) := by
  have hP := productConstant_pos
  have hn := zero_lt_one.trans_le one_le_count
  let a := 1 + 2 * productConstant + 8 * productConstant * count * U
  let b := 2 + 2 * productConstant * count ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ a + b - 1 := by
    unfold a b
    linarith only [hP, mul_nonneg (mul_nonneg hP.le hn.le) hU, mul_nonneg hP.le (sq_nonneg count)]
  have h₁ : 0 ≤ 2 * productConstant * X * (1 - X) := by
    have := sub_nonneg.mpr h
    positivity
  have h₂ : 0 ≤ ε ^ 2 * (2 * V ^ 2 + 2 * productConstant * count ^ 2 * V) := by positivity
  have h₃ : 0 ≤ b * X + a * (ε ^ 2 * (V + V ^ 2)) + (a + b - 1) * W := by positivity
  unfold microSize wordRate defect
  unfold a b at h₃
  linarith only [h₁, h₂, h₃]

end BoltzmannBlowup.Fluid.Energy
