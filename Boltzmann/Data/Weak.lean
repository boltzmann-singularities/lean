module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional equation on the open slab

For `eq:boltz` (1.1) and Theorem 1 (`theo:main`), the source is a gas Q. The
initial and terminal values are treated separately from the distributional
identity. Each pairing is required to be absolutely integrable.

The test operator is `transportTest` and the predicate is `Distributional`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set
open scoped ContDiff

/-- Open spacetime slab on which the equation is tested. -/
def openSlab : Set (ℝ × Vel × Vel) := Ioo (0 : ℝ) 2 ×ˢ univ

/-- Transport derivative of a spacetime test function. -/
def transportTest (φ : ℝ × Vel × Vel → ℝ) (z : ℝ × Vel × Vel) : ℝ :=
  fderiv ℝ φ z (1, z.2.2, 0)

/-- Distributional form of the transport equation with source Q. -/
def Distributional (f Q : Gas) : Prop :=
  ∀ φ : ℝ × Vel × Vel → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openSlab →
    IntegrableOn (fun z => f z.1 z.2.1 z.2.2 * transportTest φ z) openSlab ∧
    IntegrableOn (fun z => Q z.1 z.2.1 z.2.2 * φ z) openSlab ∧
    (∫ z in openSlab, f z.1 z.2.1 z.2.2 * transportTest φ z) +
      (∫ z in openSlab, Q z.1 z.2.1 z.2.2 * φ z) = 0

end Boltzmann
