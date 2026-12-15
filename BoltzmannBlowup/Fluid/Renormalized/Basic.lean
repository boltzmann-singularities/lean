module

public import BoltzmannBlowup.Fluid.Moments.Basic

/-!
# Renormalised solutions on closed time intervals

Remark 4, `sec:conclude`. We use the normalising functions in
Definition 2.1 of GSR, with the mass law and entropy inequality
of their Theorem 2.2. The transport derivatives are divided by
ε² in the kinetic equation and by ε in the mass equation. The
time-interval formulation includes both boundary terms, which
allows concatenation with another solution. The collision measure
is in outgoing-direction variables as in `eq:BE`.

The main declarations are `Normalizer`, `Balance`, `Renormalized`
and `Renormalized.Global`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

namespace Renormalized

/-- Normalising function and its continuous derivative on the closed
positive half-line. No condition is imposed on negative arguments. -/
structure Normalizer (Γ γ : ℝ → ℝ) : Prop where
  /-- The derivative at zero is the right derivative. -/
  derivative : ∀ z ∈ Ici 0, HasDerivWithinAt Γ (γ z) (Ici 0) z
  /-- Continuity of the derivative on the full half-line. -/
  continuous : ContinuousOn γ (Ici 0)
  /-- The quantitative condition in GSR Definition 2.1. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ici 0, |γ z| ≤ C / Real.sqrt (1 + z)

/-- Compactly supported continuously differentiable test, on phase space
or on physical space, with its time variable. -/
def Test {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (φ : ℝ × X → ℝ) :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ

/-- Product measure on a closed time interval and all phase space. -/
abbrev slab (S U : ℝ) : Measure (ℝ × Phase) :=
  (volume.restrict (Icc S U)).prod (volume.prod volume)

/-- A weak balance in which both endpoint integrals exist even at the
two ends of the slab. The derivative on the right is absolutely integrable. -/
structure Balance (S U : ℝ) (R W : ℝ → Phase → ℝ) : Prop where
  /-- Integrable boundary terms. -/
  boundary : ∀ t ∈ Icc S U, Integrable (R t) (volume.prod volume)
  /-- Absolute integrability of the right-hand side. -/
  rate : Integrable (Function.uncurry W) (slab S U)
  /-- Identity between arbitrary times on the slab. -/
  identity : ∀ a ∈ Icc S U, ∀ b ∈ Icc S U, a ≤ b →
    (∫ z, R b z ∂volume.prod volume) - (∫ z, R a z ∂volume.prod volume) =
      ∫ t in Icc a b, ∫ z, W t z ∂volume.prod volume

/-- Normalised gas density M Γ(F/M). -/
def normalized (Γ : ℝ → ℝ) (F : Gas) (t : ℝ) (z : Phase) :=
  M z.2 * Γ (F t z.1 z.2 / M z.2)

/-- The renormalised collision term in (2.4) of GSR, before division by ε². -/
def source (γ : ℝ → ℝ) (F : Gas) (t : ℝ) (z : Phase) :=
  γ (F t z.1 z.2 / M z.2) * Q (F t z.1) (F t z.1) z.2

/-- Transport derivative of a phase-space test. -/
def transport (ε : ℝ) (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) :=
  fderiv ℝ φ (t,z) (1,ε⁻¹ • z.2,0)

/-- The weak equation for the normalised gas on all subintervals. -/
def Kinetic (ε S U : ℝ) (Γ γ : ℝ → ℝ) (F : Gas) (φ : ℝ × Phase → ℝ) :=
  Balance S U
    (fun t z => normalized Γ F t z * φ (t,z))
    (fun t z => normalized Γ F t z * transport ε φ t z +
      (ε^2)⁻¹ * source γ F t z * φ (t,z))

/-- Transport derivative of a spatial test. -/
def drift (ε : ℝ) (ψ : ℝ × Vel → ℝ) (t : ℝ) (z : Phase) :=
  fderiv ℝ ψ (t,z.1) (1,ε⁻¹ • z.2)

/-- The local continuity equation in weak form. Integration in velocity
is performed together with integration in position. -/
def Mass (ε S U : ℝ) (F : Gas) (ψ : ℝ × Vel → ℝ) :=
  Balance S U (fun t z => F t z.1 z.2 * ψ (t,z.1))
    (fun t z => F t z.1 z.2 * drift ε ψ t z)

/-- Local integrability and norm continuity in phase space. -/
structure Local (S U : ℝ) (F : Gas) : Prop where
  /-- Every time slice is locally integrable. -/
  integrable : ∀ t ∈ Icc S U, ∀ K : Set Phase, IsCompact K →
    IntegrableOn (Function.uncurry (F t)) K (volume.prod volume)
  /-- The phase integral of the absolute difference tends to zero on
  each compact set, at the endpoints as well as at interior times. -/
  continuous : ∀ t ∈ Icc S U, ∀ K : Set Phase, IsCompact K →
    Tendsto (fun s => ∫ z in K, |F s z.1 z.2 - F t z.1 z.2| ∂volume.prod volume)
      (𝓝[Icc S U] t) (𝓝 0)

/-- The integrand of the entropy production is infinite at a pair
where exactly one of the incoming and outgoing products is zero.
Exclude this on a set of full measure before using the real integral.
When both products vanish, the production is zero. -/
def FinitePair (f : Vel → ℝ) (p : Vel × CollisionSpace) : Prop :=
  QplusTerm f f p.1 p.2 = 0 ↔ f p.1 * f p.2.1 = 0

/-- Finite real entropy and production, with the entropy inequality
measured from the left endpoint of the slab. -/
structure Entropy (ε S U : ℝ) (F : Gas) : Prop where
  /-- Finite relative entropy at every time. -/
  finite : ∀ t ∈ Icc S U,
    Integrable (fun z : Phase => entropyTerm z.2 (F t z.1 z.2)) (volume.prod volume)
  /-- No infinite values of the logarithmic production on a set of positive measure. -/
  pairs : ∀ᵐ t ∂volume.restrict (Icc S U),
    ∀ᵐ z ∂volume.prod (volume.prod collisionMeasure), FinitePair (F t z.1) z.2
  /-- Finite spatially integrated dissipation for almost every time. -/
  production : ∀ᵐ t ∂volume.restrict (Icc S U),
    Integrable (fun z : Vel × Vel × CollisionSpace => Moments.production (F t z.1) z.2)
      (volume.prod (volume.prod collisionMeasure))
  /-- Integrability of dissipation over the full time slab. -/
  dissipation : IntegrableOn (fun t => Moments.dissipation (F t)) (Icc S U)
  /-- The inequality in GSR (2.10). -/
  inequality : ∀ t ∈ Icc S U, entropy (F t) +
    (ε^2)⁻¹ * (∫ s in Icc S t, Moments.dissipation (F s)) ≤ entropy (F S)

end Renormalized

/-- A renormalised solution of the scaled equation on a closed slab,
with the two additional conclusions of GSR Theorem 2.2. -/
structure Renormalized (ε S U : ℝ) (F : Gas) : Prop where
  /-- Positive Knudsen number. -/
  knudsen : 0 < ε
  /-- The slab is nonempty. -/
  ordered : S ≤ U
  /-- Joint measurability on the slab, stated using a measurable extension. -/
  joint : ∃ G : Gas, Measurable (fun z : ℝ × Phase => G z.1 z.2.1 z.2.2) ∧
    ∀ t ∈ Icc S U, G t = F t
  /-- Nonnegativity on every time slice. -/
  nonnegative : ∀ t ∈ Icc S U, ∀ᵐ z ∂volume.prod volume, 0 ≤ F t z.1 z.2
  /-- Local phase norm continuity. -/
  phase : Renormalized.Local S U F
  /-- Finiteness of both gain and loss at almost every phase point. -/
  collision : ∀ t ∈ Icc S U, ∀ᵐ x, Integrable (F t x) ∧
    ∀ᵐ v, Integrable (QplusTerm (F t x) (F t x) v) collisionMeasure
  /-- Local integrability of the renormalised source for every normaliser. -/
  source_integrable : ∀ Γ γ, Renormalized.Normalizer Γ γ → ∀ K : Set Phase, IsCompact K →
    Integrable (Function.uncurry (Renormalized.source γ F))
      ((volume.restrict (Icc S U)).prod ((volume.prod volume).restrict K))
  /-- The normalised kinetic equation with endpoint terms. -/
  kinetic : ∀ Γ γ, Renormalized.Normalizer Γ γ → ∀ φ, Renormalized.Test φ →
    Renormalized.Kinetic ε S U Γ γ F φ
  /-- Local mass conservation. -/
  mass : ∀ ψ, Renormalized.Test ψ → Renormalized.Mass ε S U F ψ
  /-- Entropy bound, including the time integral of production. -/
  entropy_law : Renormalized.Entropy ε S U F

/-- A solution on the whole future half-line from time S. -/
def Renormalized.Global (ε S : ℝ) (F : Gas) := ∀ U ≥ S, Renormalized ε S U F

end BoltzmannBlowup.Fluid
