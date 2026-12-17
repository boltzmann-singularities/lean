module

public import Landau.Conventions

/-!
# Hydrodynamic fields and the focusing limit

Section 1, Theorem 1 (`theo:main`), equation (1.4) (`eq:hydro`).
The density `rho`, bulk velocity `bulk` and temperature `theta` are
defined on a single velocity slice. The limit `H b` takes value zero
at the single point `z = 0`, which has no effect on its integrals.
`HydroLimit` includes the existence of the moments as well as the
three simultaneous limits and the strict signs.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Landau

/-- Mass density of a velocity slice. -/
def rho (g : Vel → ℝ) : ℝ := ∫ v, g v

/-- Momentum density of a velocity slice. -/
def momentum (g : Vel → ℝ) : Vel := ∫ v, g v • v

/-- The raw second moment, before subtracting the bulk velocity. -/
def secondMoment (g : Vel → ℝ) : ℝ := ∫ v, ‖v‖ ^ 2 * g v

/-- Bulk velocity of a velocity slice. -/
def bulk (g : Vel → ℝ) : Vel := (rho g)⁻¹ • momentum g

/-- Temperature, with the factor three from spatial dimension. -/
def theta (g : Vel → ℝ) : ℝ :=
  (3 * rho g)⁻¹ * ∫ v, ‖v - bulk g‖ ^ 2 * g v

/-- Absolute convergence of all raw velocity moments through order two. -/
structure FiniteVelocityMoments (g : Vel → ℝ) : Prop where
  /-- Absolute convergence of the density. -/
  mass : Integrable g
  /-- Absolute convergence of the vector momentum. -/
  momentum : Integrable (fun v => g v • v)
  /-- Absolute convergence of the kinetic energy. -/
  energy : Integrable (fun v => ‖v‖ ^ 2 * g v)

/-- The limiting velocity distribution at scaled spatial location b. -/
def H (b z : Vel) : ℝ := (1 / ‖z‖ ^ 2) * Phi (‖z‖ • (b + z))

/-- Hydrodynamic conclusions of Theorem 1 (1.4). The three entries of the
limit use the same scale M at time t and the same limiting profile. -/
def HydroLimit (ε : ℝ) (f : Gas) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, FiniteVelocityMoments (f t x)) ∧
  ∀ b : Vel, FiniteVelocityMoments (H b) ∧
    Tendsto (fun t : ℝ =>
      let m := M (1 - t)
      let g := f t (ell (1 - t) • b)
      (rho g / (ε * m * L m ^ (-(3 / 4 : ℝ))), m⁻¹ • bulk g, theta g / m ^ 2))
      (𝓝[<] 1) (𝓝 (rho (H b), bulk (H b), theta (H b))) ∧
    0 < rho (H b) ∧ 0 < theta (H b) ∧ (b ≠ 0 → ⟪b, bulk (H b)⟫ < 0)

namespace Hydro

/-- Rescale a velocity distribution by amplitude a and velocity scale m. -/
def dilate (a m : ℝ) (g : Vel → ℝ) (z : Vel) : ℝ := a * g (m • z)

/-- Multiplicative normalisation of the velocity profile at scale m. -/
def factor (ε m : ℝ) : ℝ := m ^ 2 * L m ^ (3 / 4 : ℝ) / ε

/-- The velocity distribution in the rescaled variables of §4.2. -/
def rescaled (ε : ℝ) (f : Gas) (b : Vel) (t : ℝ) : Vel → ℝ :=
  dilate (factor ε (M (1 - t))) (M (1 - t)) (f t (ell (1 - t) • b))

end Hydro
end Landau
