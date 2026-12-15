module

public import BoltzmannBlowup.Fluid.Perturb.Main
public import BoltzmannBlowup.Fluid.Moments.Spatial

/-!
# A common constant for the first spatial derivatives

The estimates in `eq:control` and `eq:error` use one constant fixed
before the temperature parameter and both pulse cutoffs. We formulate
the spatial estimates using the full Fréchet derivative and also give
the individual columns for the moment and current estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb


/-- The spatial derivatives, attenuation and velocity increments needed in
Sections 5 and 6. The constant is an explicit parameter. -/
structure Bounds (ε T C : ℝ) (G H F : Gas) : Prop where
  /-- Strict positivity of the common upper bound. -/
  pos : 0 < C
  /-- Differentiability of the gas and the attenuated pulse. -/
  differentiable : ∀ t ∈ Ico 0 T, ∀ x v,
    DifferentiableAt ℝ (fun y => F t y v) x ∧
    DifferentiableAt ℝ (fun y => pulse ε T H F t y v) x
  /-- Spatial derivative of the solution. -/
  solution : ∀ t ∈ Ico 0 T, ∀ x v,
    ‖fderiv ℝ (fun y => F t y v) x‖ ≤ C * weight ε T t x v
  /-- The absolute mass of a spatial increment is at most its length times C k. -/
  increments : Moments.IncrementMass T C F
  /-- Fast-flight attenuation in Section 6. -/
  attenuation : ∀ t ∈ Ico 0 T, ∀ x v,
    |action ε F t x v - t| ≤ C * bracket v ^ (-transportB)
  /-- Derivative of the integrated absorption along a flight. -/
  action_derivative : ∀ t ∈ Ico 0 T, ∀ x v,
    DifferentiableAt ℝ (fun y => action ε F t y v) x ∧
    ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ C
  /-- Comparing the absorption multiplier to that of the unit background. -/
  coefficient_error : ∀ t ∈ Ico 0 T, ∀ x v,
    |coefficient ε T F t x v - leading ε T t| ≤ C * bracket v ^ (-transportB)
  /-- Spatial derivative of the absorption multiplier. -/
  coefficient_derivative : ∀ t ∈ Ico 0 T, ∀ x v,
    DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x ∧
    ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ C
  /-- The attenuated packet derivative has the differentiated narrow profile. -/
  pulse_gradient : ∀ t ∈ Ico 0 T, ∀ x v,
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x‖ ≤ C * narrow ε T decayQ t x v
  /-- The remainder derivative admits a pure velocity power bound. -/
  remainder_gradient : ∀ t ∈ Ico 0 T, ∀ x v,
    DifferentiableAt ℝ (fun y => remainder ε T G H F t y v) x ∧
    ‖fderiv ℝ (fun y => remainder ε T G H F t y v) x‖ ≤ C * tail v
  /-- The difference from the derivative using homogeneous absorption. -/
  error_gradient : ∀ t ∈ Ico 0 T, ∀ x v,
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x -
      leading ε T t • fderiv ℝ (fun y => H t y v) x‖ ≤
      C * (narrow ε T (decayQ + transportB) t x v + narrow ε T decayP t x v)

namespace Bounds

variable {ε T C : ℝ} {G H F : Gas}

/-- Coordinate derivative of the full solution. -/
theorem derivative (h : Bounds ε T C G H F) :
    ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx F i t x v| ≤ C * (narrow ε T decayQ t x v + bracket v ^ (-(7:ℝ)/2)) :=
  fun i t ht x v => (abs_axis_le _ i).trans (h.solution t ht x v)

/-- Input for the global weighted moments. -/
theorem spatial (h : Bounds ε T C G H F) :
    Moments.Spatial ε T F (pulse ε T H F) :=
  ⟨h.differentiable, C, h.pos, h.derivative⟩

/-- Coordinate version of the attenuated pulse estimate. -/
theorem pulse_bound (h : Bounds ε T C G H F) :
    ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx (pulse ε T H F) i t x v| ≤ C * narrow ε T decayQ t x v :=
  fun i t ht x v => (abs_axis_le _ i).trans (h.pulse_gradient t ht x v)

/-- Coordinate version of the remainder estimate. -/
theorem remainder_bound (h : Bounds ε T C G H F) :
    ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx (remainder ε T G H F) i t x v| ≤ C * bracket v ^ (-(7:ℝ)/2) :=
  fun i t ht x v => (abs_axis_le _ i).trans (h.remainder_gradient t ht x v).2

/-- Coordinate version of the attenuated derivative error. -/
theorem error (h : Bounds ε T C G H F) :
    ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx (pulse ε T H F) i t x v - leading ε T t * Pulse.dx H i t x v| ≤
        C * (narrow ε T (decayQ + transportB) t x v + narrow ε T decayP t x v) := by
  intro i t ht x v
  let L := fderiv ℝ (fun y => pulse ε T H F t y v) x -
    leading ε T t • fderiv ℝ (fun y => H t y v) x
  have hl : |L (axis i)| ≤ ‖L‖ := by
    simpa [Real.norm_eq_abs,axis] using L.le_opNorm (axis i)
  exact hl.trans (h.error_gradient t ht x v)

/-- Forgetting the common constant gives the earlier perturbation estimates. -/
theorem output (h : Bounds ε T C G H F) : Perturb.Output ε T G H F :=
  ⟨h.spatial, ⟨C,h.pos,h.pulse_bound⟩, ⟨C,h.pos,h.remainder_bound⟩,
    ⟨C,h.pos,h.error⟩⟩

end Bounds

end BoltzmannBlowup.Fluid.UniformPerturb
