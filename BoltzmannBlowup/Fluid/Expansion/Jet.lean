module

public import BoltzmannBlowup.Fluid.Expansion.Action

/-!
# Coefficients of the regular expansion

The pointwise algebra of §2 (`sec:regular`, `eq:approx`) uses only
a finite jet of the fluid variables. We take a static thermal cutoff
and put the resulting transport error into `thermalRemainder`. The
second microscopic corrector is used as a collision source, without
differentiating it. Main definitions `Jet.first`, `Jet.second`,
`Jet.profile` and `Jet.remainder`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- Fluid variables and the derivatives appearing in the expansion at
one point. The component index precedes the derivative indices. -/
structure Jet where
  /-- Velocity. -/
  u : Vel
  /-- Pressure. -/
  p : ℝ
  /-- Thermal fluctuation. -/
  theta : ℝ
  /-- First spatial derivative of the velocity. -/
  du : Table
  /-- Second spatial derivative of the velocity. -/
  ddu : Cube
  /-- Pressure gradient. -/
  dp : Row
  /-- Thermal gradient. -/
  dTheta : Row
  /-- Thermal Hessian. -/
  ddTheta : Table
  /-- Time derivative of the velocity. -/
  uTime : Row
  /-- Time derivative of the velocity gradient. -/
  duTime : Table
  /-- Time derivative of the pressure. -/
  pTime : ℝ

namespace Jet

/-- Pointwise identities coming from incompressibility and momentum balance. -/
structure Compatible (J : Jet) : Prop where
  /-- Vanishing divergence. -/
  div : ∑ i, J.du i i = 0
  /-- Spatial derivative of the divergence. -/
  dDiv : ∀ k, ∑ i, J.ddu i i k = 0
  /-- Symmetry of second spatial derivatives. -/
  symm : ∀ i j k, J.ddu i j k = J.ddu i k j
  /-- Momentum equation with viscosity two. -/
  momentum : ∀ i, J.uTime i + (∑ j, J.u j * J.du i j) + J.dp i =
    2 * ∑ j, J.ddu i j j

variable (J : Jet)

/-- Leading mode before the square root Maxwellian is restored. -/
def zeroth (v : Vel) : ℝ := lead J.u J.theta v

/-- First correction after removal of the squared collision invariant. -/
def core (v : Vel) : ℝ :=
  J.p - ‖J.u‖ ^ 2 / 2 - 2 * quad J.du v - J.theta * ⟪v, J.u⟫ +
    3 * (1 - C v) * form J.dTheta v

/-- Full first correction. -/
def first (v : Vel) : ℝ := J.zeroth v ^ 2 / 2 + J.core v

/-- Tensor multiplying the cubic terms in the order-zero residual. -/
def drift (i j k : Idx) : ℝ := J.u k * J.du i j - 2 * J.ddu i j k

/-- Polynomial whose image under the linearised collision operator gives
the order-zero microscopic residual. -/
def second (v : Vel) : ℝ :=
  dual₃ inverseCubic J.drift v + J.theta * dual₂ inverseQuartic J.du v

/-- Transport of the leading mode. -/
def transportZero (v : Vel) : ℝ := quad J.du v + C v * form J.dTheta v

/-- Time derivative of the leading mode. -/
def timeZero (v : Vel) : ℝ := form J.uTime v

/-- Transport of one half of the squared fluid speed. -/
def speedFlux (v : Vel) : ℝ := ∑ i, J.u i * form (J.du i) v

/-- Transport of the first correction. -/
def transportFirst (v : Vel) : ℝ :=
  J.zeroth v * J.transportZero v +
    (form J.dp v - J.speedFlux v - 2 * triple J.ddu v -
      (form J.dTheta v * ⟪v, J.u⟫ + J.theta * quad J.du v) +
      3 * (1 - C v) * quad J.ddTheta v)

/-- Time derivative of the first correction. -/
def timeFirst (v : Vel) : ℝ :=
  J.zeroth v * J.timeZero v +
    (J.pTime - (∑ i, J.u i * J.uTime i) - 2 * quad J.duTime v - J.theta * J.timeZero v)

/-- The linear thermal error, small for a slowly varying cutoff. -/
def thermalRemainder (v : Vel) : ℝ :=
  (C v - 1) * ⟪v, J.u⟫ * form J.dTheta v + 3 * (1 - C v) * quad J.ddTheta v

/-- The quadratic thermal error, of size at most order ε. -/
def quadraticRemainder (v : Vel) : ℝ :=
  C v ^ 2 * J.theta * form J.dTheta v

/-- Approximate fluctuation, with the square root weight restored. -/
def profile (ε : ℝ) : Vel → ℝ :=
  weighted (fun v => J.zeroth v + ε * J.first v)

/-- Remainder outside the range of the explicitly calculated collision sources. -/
def remainder (ε : ℝ) : Vel → ℝ :=
  weighted (fun v => J.thermalRemainder v + J.quadraticRemainder v + ε * J.timeFirst v)

/-- First collision source in the comparison inequality. -/
def source₁ : Vel → ℝ := weighted (fun v => -2 * J.second v)

/-- Second collision source. -/
def source₂ : Vel → ℝ := weighted J.first

/-- Third collision source. -/
def source₃ (ε : ℝ) : Vel → ℝ :=
  weighted (fun v => -2 * J.zeroth v - ε * J.first v)

/-- Directional derivative of the approximate fluctuation along a free flight. -/
def derivative (ε : ℝ) (v : Vel) : ℝ :=
  sqrtM v * (J.timeZero v + ε⁻¹ * J.transportZero v +
    ε * (J.timeFirst v + ε⁻¹ * J.transportFirst v))

end Jet

end BoltzmannBlowup.Fluid.Expansion
