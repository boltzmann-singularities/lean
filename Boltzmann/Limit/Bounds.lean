module

public import Boltzmann.Estimates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transport bounds for compactness

The uniform estimates `eq:uniform` (4.6) in §4 are used in §5 by restricting the
velocity to bounded sets. We record the required phase estimates in
`PhaseBounds` and a common integrable majorant for each transported phase
derivative in `TransportBounds`. The exceptional focusing time is omitted
only from the derivative estimate.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory
open scoped ContDiff

/-- Fixed-time phase smoothness and uniform bounds for all unweighted phase derivatives. -/
structure PhaseBounds (F : ℕ → Gas) : Prop where
  /-- Smoothness in both phase variables. -/
  smooth : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞
    (fun z : Vel × Vel => F n t z.1 z.2)
  /-- The constant can depend on phase order, but is uniform in the regularisation. -/
  bound : ∀ j : ℕ, ∃ B : ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v : Vel,
    ‖phaseD j (F n) t x v‖ ≤ B

/-- A phase derivative evaluated along a free characteristic. -/
def phaseAlong (j : ℕ) (f : Gas) (y v : Vel) (t : ℝ) :=
  phaseD j f t (y + t • v) v

/-- Transport estimates in the form used at the start of §5. -/
structure TransportBounds (F : ℕ → Gas) : Prop where
  /-- The traces are continuous also at the focus. -/
  continuous : ∀ (j n : ℕ) (y v : Vel), ContinuousOn (phaseAlong j (F n) y v) (Icc 0 2)
  /-- On bounded velocity sets a single integrable function controls derivatives away
  from the focus. The majorant can depend on the velocity radius and phase order. -/
  derivative : ∀ (j : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧
    ∀ (n : ℕ) (y v : Vel), ‖v‖ ≤ R → ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 →
      DifferentiableAt ℝ (phaseAlong j (F n) y v) t ∧
      ‖deriv (phaseAlong j (F n) y v) t‖ ≤ M t

/-- Integral increments along free characteristics, uniform at bounded velocity. -/
def PhaseIncrements (F : ℕ → Gas) : Prop :=
  ∀ (j : ℕ) (R : ℝ), 0 < R → ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 2) ∧
    ∀ (n : ℕ) (y v : Vel), ‖v‖ ≤ R → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 2 →
      ‖phaseAlong j (F n) y v t - phaseAlong j (F n) y v s‖ ≤ ∫ a in s..t, M a

end Boltzmann
