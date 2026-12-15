module

public import BoltzmannBlowup.Fluid.HeatExpansion.Quintic
public import BoltzmannBlowup.Fluid.Expansion.Balance

/-!
# Thermal expansion at a point of the fluid slab

In §2 (`sec:regular`, `eq:approx`) the temperature solves a transported
heat equation. Relative to the fixed-temperature algebra, the derivative
of the leading mode acquires a scalar term. `Point.preimage` includes both
its radial part and the degree-five term from the local Maxwellian.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion

/-- Values of the fluid fields and derivatives at one point. The extra entries are
the temporal derivatives needed for the evolving temperature. -/
structure Point where
  /-- Spatial jet, velocity time derivatives and pressure time derivative. -/
  jet : Jet
  /-- Temperature time derivative. -/
  dot : ℝ
  /-- Spatial gradient of the temperature time derivative. -/
  gradDot : Row

namespace Point

variable (P : Point)

/-- Tensor arising from transport and diffusion of temperature. -/
def matrix (i j : Idx) := P.jet.u i * P.jet.dTheta j - 3 * P.jet.ddTheta i j

/-- Compatibility with both fluid equations at this point. -/
structure Compatible : Prop where
  /-- Velocity solves Navier–Stokes with viscosity two. -/
  velocity : P.jet.Compatible
  /-- Thermal diffusivity three gives the scalar trace relation. -/
  temperature : P.dot = -(∑ i, P.matrix i i)

/-- The first correction before multiplication by the square root Maxwellian. -/
def first (v : Vel) := P.jet.first v + P.jet.theta ^ 2 * offset v

/-- The leading time derivative before restoring the Gaussian. -/
def timeZero (v : Vel) := P.jet.timeZero v + C v * P.dot

/-- The time derivative of the first correction. -/
def timeFirst (v : Vel) :=
  P.jet.timeFirst v + P.jet.zeroth v * (C v * P.dot) - P.dot * ⟪v,P.jet.u⟫ +
    3 * (1 - C v) * form P.gradDot v + 2 * offset v * (P.jet.theta * P.dot)

/-- The first correction transported in the direction of the velocity. -/
def transportFirst (v : Vel) :=
  P.jet.transportFirst v + 2 * offset v * (P.jet.theta * form P.jet.dTheta v)

/-- The preimage of the entire order-one streaming term under the linearised
collision operator. It enters as a collision source. -/
def preimage (v : Vel) :=
  P.jet.second v +
    (dual₂ inverseQuartic P.matrix v + (∑ i, P.matrix i i) * inverseRadial v) +
    P.jet.theta * (2 * factor v * form P.jet.dTheta v)

/-- The initial two terms of the expansion, with their common Gaussian factor. -/
def profile (ε : ℝ) := weighted (fun v => P.jet.zeroth v + ε * P.first v)

/-- Collision source against the equilibrium. -/
def source₁ := weighted (fun v => -2 * P.preimage v)

/-- The first correction enters the remaining bilinear collision source. -/
def source₂ := weighted P.first

/-- Second factor in the bilinear collision source. -/
def source₃ (ε : ℝ) := weighted (fun v => -2 * P.jet.zeroth v - ε * P.first v)

/-- All terms outside the collision sources reduce to ε times a smooth time derivative. -/
def remainder (ε : ℝ) := weighted (fun v => ε * P.timeFirst v)

/-- Derivative along a free characteristic with the Gaussian weight restored. -/
def derivative (ε : ℝ) (v : Vel) :=
  sqrtM v * (P.timeZero v + ε⁻¹ * P.jet.transportZero v +
    ε * (P.timeFirst v + ε⁻¹ * P.transportFirst v))

/-- The matrix contracted against two copies of the velocity. -/
theorem quad_matrix (v : Vel) :
    quad P.matrix v =
      ⟪v,P.jet.u⟫ * form P.jet.dTheta v - 3 * quad P.jet.ddTheta v := by
  have hr (i) :
      form (P.matrix i) v = P.jet.u i * form P.jet.dTheta v -
        3 * form (P.jet.ddTheta i) v := by
    simp only [matrix,form,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← form_eq_inner]
  simp only [quad,hr,show form (fun i => P.jet.u i) v = ∑ i, v i * P.jet.u i from rfl,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Compatible

variable {P}

/-- The extra term in the first correction belongs to the kernel and hence does
not alter the order ε⁻¹ identity. -/
theorem first_balance (h : P.Compatible) (v : Vel) :
    lin P.first v =
      Regular.Γ (weighted P.jet.zeroth) (weighted P.jet.zeroth) v -
        sqrtM v * P.jet.transportZero v := by
  have hs := linear_offset.scale (P.jet.theta ^ 2)
  unfold first
  rw [lin_add h.velocity.first_growth hs.growth,hs.apply,h.velocity.first_balance]
  simp only [weighted,mul_zero,add_zero]

/-- No spatial smallness of the temperature is needed for this cancellation. The heat
equation removes the macroscopic radial trace. -/
theorem linear_preimage (h : P.Compatible) :
    LinearAction P.preimage (fun v => P.timeZero v + P.transportFirst v) := by
  have hc := (h.velocity.linear_second.add (linear_matrix P.matrix)).add
    ((linear_form_quintic P.jet.dTheta).scale P.jet.theta)
  refine hc.congr (fun _ => rfl) fun v => ?_
  rw [P.quad_matrix]
  unfold timeZero transportFirst Jet.thermalRemainder Jet.quadraticRemainder factor
  rw [h.temperature]
  ring

end Compatible

end Point

end BoltzmannBlowup.Fluid.Thermal.Profile
