module

public import BoltzmannSoft.Parameters
public import BoltzmannSoft.Spatial.Difference

/-!
# First-axis traces and the two stencils

Theorem 1 (`theo:main`) and §2.6, `eq:diff` (2.11).
`firstAxisTrace` fixes zero velocity and samples the first coordinate.
`spatialDifference` uses the exact derivative order m = ⌊ℓ⌋ + 1.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannSoft

/-- The value at position r e₁ and velocity zero, with time held fixed. -/
def firstAxisTrace (f : Gas) (t r : ℝ) : ℝ :=
  f t (EuclideanSpace.single (0 : Fin 3) r) 0

/-- The forward difference of the order prescribed by the kernel. -/
def spatialDifference (k : Kernel) : (ℕ → ℝ) → ℝ :=
  if differenceOrder k = 2 then secondDiff else thirdDiff

/-- The selected stencil always uses precisely the prescribed order. -/
theorem spatial_difference_cases (k : Kernel) :
    (differenceOrder k = 2 ∧ spatialDifference k = secondDiff) ∨
    (differenceOrder k = 3 ∧ spatialDifference k = thirdDiff) := by
  rcases difference_order_cases k with hm | hm <;> simp [spatialDifference, hm]

end BoltzmannSoft
