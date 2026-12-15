module

public import BoltzmannBlowup.Fluid.Perturb.Comparison
public import BoltzmannBlowup.Fluid.Mild.Kernel

/-!
# Collision bounds for a displaced pair

This is the derivative-weight analogue of the value estimates in
`eq:gain`. The gain has a pure velocity tail while the signed operator
retains the transported terms through its loss part.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B t C a : ℝ} {x y : Vel} {f g : Vel → ℝ}

/-- Uniform velocity-integral estimates on the weight for spatial differences. -/
structure Kernel (ε T U C : ℝ) : Prop where
  /-- Positive constant. -/
  pos : 0 < C
  /-- Collision gain with a differentiated input. -/
  gain : ∀ t ∈ regularTimes T U, ∀ x v, Gain.Bound (weight ε T t x) (envelope ε T t x) v
    (C * timeWeight T t * tail v)
  /-- Velocity mass of the derivative weight. -/
  number : ∀ t ∈ regularTimes T U, ∀ x,
    IntegralBound volume (weight ε T t x) (C * timeWeight T t)

/-- A common constant for the two differentiated estimates. -/
theorem kernel (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1) :
    ∃ C, Kernel ε T U C := by
  obtain ⟨A,hA,ha⟩ := gain_derivative hε hT
  obtain ⟨D,hD,hd⟩ := mass_derivative hε hT
  refine ⟨A+D, by positivity, fun t ht x v => ?_, fun t ht x => ?_⟩
  · refine (ha t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x v).enlarge ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (timeWeight_nonneg _ _))
      (tail_pos _).le
  · refine (hd t (Icc_subset_Icc le_rfl hU ht.1) ht.2 x).enlarge ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (timeWeight_nonneg _ _)

/-- One rate for the signed source. -/
def changeRate (ε B C : ℝ) := (ε^2)⁻¹ * (517*B*C)

/-- The gain increment is bounded independently of position. -/
theorem Kernel.plus (h : Kernel ε T U C) (ht : t ∈ regularTimes T U)
    (hi : Increment ε T t B a x y f g) (v : Vel) :
    |Qplus f f v - Qplus g g v| ≤ 514*a*B*(C*timeWeight T t*tail v) :=
  hi.gain_bound (h.gain _ ht _ v) (h.gain _ ht _ v)

/-- A common rate for the signed collision operator at two positions. -/
theorem Kernel.source (h : Kernel ε T U C) (ht : t ∈ regularTimes T U)
    (hi : Increment ε T t B a x y f g) (v : Vel) :
    |(ε^2)⁻¹ * Q f f v - (ε^2)⁻¹ * Q g g v| ≤
      changeRate ε B C * a * timeWeight T t * (weight ε T t x v + weight ε T t y v) := by
  have h₁ := h.plus ht hi v
  have h₂ := hi.loss_bound (h.number _ ht x) (h.number _ ht y) v
  have ha := hi.factor
  have hB := hi.nonneg
  have hc := h.pos
  have hk := timeWeight_nonneg T t
  have hv : tail v ≤ weight ε T t x v + weight ε T t y v :=
    (tail_le _ _ _ _ _).trans (le_add_of_nonneg_right (weight_pos _ _ _ _ _).le)
  have h₃ := mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 514*a*B*C*timeWeight T t)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε^2)⁻¹), Q_self, Q_self,
    sub_sub_sub_comm, changeRate]
  simp only [mul_assoc (ε^2)⁻¹]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [h₁,h₂,h₃]))
    (by positivity)

/-- The velocity density is Lipschitz with an integrable-in-time constant. -/
theorem Kernel.mass (h : Kernel ε T U C) (ht : t ∈ regularTimes T U)
    (hi : Increment ε T t B a x y f g) :
    |Fluid.mass f - Fluid.mass g| ≤ a * (C*timeWeight T t + C*timeWeight T t) :=
  hi.mass_bound (h.number _ ht _) (h.number _ ht _)

end BoltzmannBlowup.Fluid.Perturb
