module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Rapid phase decay

The regularity argument following `eq:mom` (5.1) in §5 uses the transported
bracket H and, for the cutoff family, the velocity bracket V.

The predicate `Rapid` quantifies the bounds over the whole slab and every phase
derivative order.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set

/-- Uniform rapid decay of every phase derivative in the chosen weight. -/
def Rapid (f U : Gas) : Prop :=
  ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ z : Vel × Vel,
    U t z.1 z.2 ^ N * ‖iteratedFDeriv ℝ j (fun p : Vel × Vel => f t p.1 p.2) z‖ ≤ C

end Boltzmann
