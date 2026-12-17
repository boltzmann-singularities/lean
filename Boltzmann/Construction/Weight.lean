module

public import Boltzmann.Geometry.LargeDefs

/-!
# The weight E for both angular laws

The singular angular law uses the explicit primitive in (3.4) `eq:phi`. In the
cutoff case (3.3) `eq:large` with δ = 0 is added. This permits a different time
profile on each characteristic, as needed for (4.6) `eq:uniform`.

Main declarations
* `collisionWeight`
* `collisionWeight_noncutoff`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Geometry

/-- The common weight for the two cases of `lem:geometry`. -/
def collisionWeight (p γ s : ℝ) {N : Bool} (A : AngularLaw s N) : Gas := fun t x v =>
  E (eta p γ s) t x v + if N then 0 else (large A.μ 0 p γ (ell p γ s) t x v).toReal

/-- The noncutoff weight is exactly the explicit E in `eq:phi`. -/
@[simp] theorem collisionWeight_noncutoff (p γ s : ℝ) (A : AngularLaw s true) :
    collisionWeight p γ s A = E (eta p γ s) := by
  funext t x v
  simp [collisionWeight]

/-- The cutoff integral only enlarges E. -/
theorem E_le_collisionWeight (p γ s : ℝ) {N : Bool} (A : AngularLaw s N)
    (t : ℝ) (x v : Vel) :
    E (eta p γ s) t x v ≤ collisionWeight p γ s A t x v := by
  unfold collisionWeight
  apply le_add_of_nonneg_right
  split <;> positivity

/-- The common weight dominates one on all phase space. -/
theorem one_le_collisionWeight (p γ s : ℝ) {N : Bool} (A : AngularLaw s N)
    (t : ℝ) (x v : Vel) : 1 ≤ collisionWeight p γ s A t x v :=
  (one_le_E _ _ _ _).trans (E_le_collisionWeight _ _ _ _ _ _ _)

end Boltzmann
