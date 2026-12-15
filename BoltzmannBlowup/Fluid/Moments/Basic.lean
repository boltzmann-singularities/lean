module

public import BoltzmannBlowup.Fluid.Mild.Basic

/-!
# Velocity moments and entropy through the focusing time

These statements provide the bounds in `eq:integrated` of §5 and the
strong trace and entropy identity in `th:main` (i). The weight in the
strong topology is the full second moment. The spatially uniform gas
is subtracted before taking a phase norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

/-- The spatially homogeneous reference gas on phase space. -/
def equilibrium (_x v : Vel) := M v

/-- Finiteness of a weighted phase norm, with a quantitative bound. -/
structure Bound (j : ℝ) (f : Vel → Vel → ℝ) (C : ℝ) : Prop where
  /-- The density is a jointly measurable representative. -/
  measurable : Measurable (Function.uncurry f)
  /-- Finiteness before taking the real-valued integral. -/
  integrable : Integrable (phaseWeight j f) (volume.prod volume)
  /-- Bound on the integral. -/
  le : phaseNorm j f ≤ C

/-- Entropy production per pair of velocities and outgoing direction. -/
def production (f : Vel → ℝ) (p : Vel × CollisionSpace) :=
  let a := QplusTerm f f p.1 p.2
  let b := f p.1 * f p.2.1
  (a - b) * Real.log (a / b) / 4

/-- Entropy dissipation of a phase density, with the angular probability law. -/
def dissipation (f : Vel → Vel → ℝ) :=
  ∫ z : Vel × Vel × CollisionSpace, production (f z.1) z.2
    ∂volume.prod (volume.prod collisionMeasure)

/-- Trace and entropy properties from §5 on the whole closed time interval. -/
structure Trace (ε U : ℝ) (F : Gas) : Prop where
  /-- The fluctuation is uniformly integrable with two velocity moments. -/
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, Bound 2 (F t - equilibrium) C
  /-- Strong continuity in the weighted phase norm, including the trace. -/
  continuous : ∀ t ∈ Icc 0 U,
    Tendsto (fun s => phaseNorm 2 (F s - F t)) (𝓝[Icc 0 U] t) (𝓝 0)
  /-- The signed collision source has integrable second moment in spacetime. -/
  source : Integrable (fun p : ℝ × Phase =>
      phaseWeight 2 (fun x => Q (F p.1 x) (F p.1 x)) p.2)
    ((volume.restrict (Icc 0 U)).prod (volume.prod volume))
  /-- Integrability along every free flight. -/
  flight : ∀ y v, IntegrableOn (fun s =>
    (ε ^ 2)⁻¹ * Q (F s (freeX ε s y v)) (F s (freeX ε s y v)) v) (Icc 0 U)
  /-- The characteristic formula at all points of the interval. -/
  mild : ∀ t ∈ Icc 0 U, ∀ y v,
    F t (freeX ε t y v) v = F 0 y v + ∫ s in Icc 0 t,
      (ε ^ 2)⁻¹ * Q (F s (freeX ε s y v)) (F s (freeX ε s y v)) v
  /-- Finiteness of relative entropy on every slice. -/
  entropy_integrable : ∀ t ∈ Icc 0 U,
    Integrable (fun z : Phase => entropyTerm z.2 (F t z.1 z.2)) (volume.prod volume)
  /-- Continuity of the total relative entropy. -/
  entropy_continuous : ContinuousOn (fun t => entropy (F t)) (Icc 0 U)
  /-- Finiteness of the nonnegative dissipation integrand for almost every time. -/
  production_integrable : ∀ᵐ t ∂volume.restrict (Icc 0 U),
    Integrable (fun z : Vel × Vel × CollisionSpace => production (F t z.1) z.2)
      (volume.prod (volume.prod collisionMeasure))
  /-- The dissipation is integrable in time. -/
  dissipation_integrable : IntegrableOn (fun t => dissipation (F t)) (Icc 0 U)
  /-- Entropy identity on every closed subinterval starting at zero. -/
  identity : ∀ t ∈ Icc 0 U, entropy (F t) +
    (ε ^ 2)⁻¹ * (∫ s in Icc 0 t, dissipation (F s)) = entropy (F 0)

/-- Integrated bounds (5.5) on the remainder and the background, including
their first spatial derivatives before the focus. -/
def Integrated (T : ℝ) (G R : Gas) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T,
    Bound 2 (R t) C ∧ Bound 2 (G t - equilibrium) C ∧
    ∀ i, Bound (7 / 4) (Pulse.dx R i t) C ∧ Bound (7 / 4) (Pulse.dx G i t) C

/-- The part of the spatial regularity and the derivative bounds in
`eq:control` needed to prove (5.5) by finite differences. -/
structure Spatial (ε T : ℝ) (F A : Gas) : Prop where
  /-- Existence of the two spatial derivatives. -/
  differentiable : ∀ t ∈ Ico 0 T, ∀ x v, DifferentiableAt ℝ (fun y => F t y v) x ∧
    DifferentiableAt ℝ (fun y => A t y v) x
  /-- Uniform pointwise control of the derivatives of the total gas. -/
  derivative : ∃ D : ℝ, 0 < D ∧ ∀ i t, t ∈ Ico 0 T → ∀ x v,
    |Pulse.dx F i t x v| ≤ D * (narrow ε T decayQ t x v + bracket v ^ (-(7 : ℝ) / 2))

end BoltzmannBlowup.Fluid.Moments
