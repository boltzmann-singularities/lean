module

public import Boltzmann.Collision.Operator
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Finite angular mass dynamics

Section 4 constructs solutions for each regularisation in the space
of continuous gas densities controlled by the transported envelope.
The time interval may be shorter than the whole slab while performing
the continuation argument.

Section 4 (`sec:construction`). See `Regularized`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set

/-- The fixed-kernel equation, with no angular singularity in time. -/
structure Regularized (p : ℝ) (a : ℝ → ℝ) (μ : Measure ℝ)
    (g : Vel → Vel → ℝ) (T : ℝ) (f : Gas) : Prop where
  /-- Initial values. -/
  initial : ∀ x v, f 0 x v = g x v
  /-- Positivity is preserved by the iteration. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ f t x v
  /-- Joint continuity. -/
  continuous : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ univ)
  /-- A bound that may depend on the regularisation. -/
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, |f t x v| ≤ B * W p t x v
  /-- The derivative along each line is the integral in Carleman's variables. -/
  transport : ∀ t ∈ Icc (0 : ℝ) T, ∀ y v, HasDerivWithinAt
    (fun r => f r (y + r • v) v) (carleman a μ (f t (y + t • v)) (f t (y + t • v)) v)
    (Icc 0 T) t

end Boltzmann
