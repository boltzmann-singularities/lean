module

public import Landau.Conventions

/-!
# Scalar Coulomb potentials

Notation for the kernel and shell estimates of §2 (`eq:kernel`, `eq:shell`)
and the differentiated incoming profiles of §4 (`eq:Hj`). The singular
weight is defined with Lean's total inverse at zero. All estimates include
absolute integrability, so that this choice at a single point is immaterial.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Landau

/-- Integrand of the positive comparison potential in moving coordinates. -/
def coulomb (s : ℝ) (y v u : Vel) : ℝ :=
  ‖u‖⁻¹ * P (y - s • u) (v - u)

/-- Scalar potential ℐ in (`eq:kernel`). -/
def potential (s : ℝ) (y v : Vel) : ℝ := ∫ u, coulomb s y v u

/-- The contribution of velocities with Japanese bracket in `[m, 2m)`. -/
def shellPotential (s m : ℝ) (y v : Vel) : ℝ :=
  ∫ u in {u : Vel | bracket (v - u) ∈ Ico m (2 * m)}, coulomb s y v u

/-- Size Hⱼ* of the j-th spatial weight integral in (`eq:Hj`). -/
def Hstar (j : ℕ) (s : ℝ) : ℝ := D (M s) ^ j / L (M s) ^ (3 / 4 : ℝ)

end Landau
