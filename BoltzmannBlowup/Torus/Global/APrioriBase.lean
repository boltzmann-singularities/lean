module

public import BoltzmannBlowup.Torus.Global.Continuation

/-!
# Notation for the a priori bounds of §5

The mass `aprioriMass d` of the datum and the restriction `aprioriNz` of the
Fourier bound `eq:four` (4.3) to the non-zero modes, used throughout the a
priori bounds of §5 (`sec:global`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Notation -/

/-- The mass `∬ datum d` of the datum, i.e. `ε m` in the paper. -/
def aprioriMass (d : ℝ) : ℝ := ∫ z, datum d z.1 z.2 ∂phase

/-- The moving-frame Fourier bound (4.3) restricted to the non-zero modes. -/
def aprioriNz (N : ℝ) (g : Vel → Vel → ℝ) (t : ℝ) : Prop :=
  ∀ k : Lattice, k ≠ 0 → ∀ η : Vel,
    bracket (η - (τ t * (2 * Real.pi)) • lat k) ^ 6 * ‖fourierSlice g k η‖ ≤ N * bB k

end BoltzmannBlowup.Torus
