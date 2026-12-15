module

public import BoltzmannBlowup.Fluid.Regular.Basic

/-!
# Quadratic preparation of the regular gas

For §2 (`sec:regular`, `eq:approx`) only the leading fluctuation and a
uniformly bounded first correction at time zero are required. We use a
positive quadratic polynomial in the leading fluctuation instead of an
exact local Maxwellian. This retains the entropy limit and gives a
uniform lower Maxwellian. Main declarations `lead` and `datum`.
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- Thermal polynomial with zero energy moment. -/
def C (v : Vel) : ℝ := (‖v‖ ^ 2 - 5) / 2

/-- Hydrodynamic fluctuation after extracting the square root Maxwellian. -/
def lead (u : Vel) (θ : ℝ) (v : Vel) : ℝ := ⟪v, u⟫ + C v * θ

/-- Prepared fluctuation indexed by the density parameter. -/
def datum (ε : ℝ) (U : Vel → Vel) (ψ : Vel → ℝ) : Gas := fun a x v =>
  let h := lead (U x) (a * ψ x) v
  sqrtM v * (h + ε * h ^ 2)

end BoltzmannBlowup.Fluid.Expansion
