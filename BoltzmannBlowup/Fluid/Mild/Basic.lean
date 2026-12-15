module

public import BoltzmannBlowup.Fluid.Basic
public import BoltzmannBlowup.Fluid.Pulse.Output
public import BoltzmannBlowup.Fluid.Regular.Background

/-!
# The mild solution and its decomposition

Section 5, `eq:datum` (5.1), `eq:split` (5.2), `eq:control` (5.3)
and `eq:remainder` (5.4). The time endpoint U can be the focusing time
T or a little larger. The equation holds as a characteristic integral
identity also at T. The definitions `Solution` and `Perturbation`
record the initial value, signed equation, positivity and pointwise
bounds before spatial differentiation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Mild

/-- The integral of the number density over a backward flight. -/
def action (ε : ℝ) (F : Gas) (t : ℝ) (x v : Vel) :=
  ∫ s in Icc 0 t, rho F s (freeX ε (s - t) x v)

/-- The attenuated pulse A in (5.2). -/
def pulse (ε T : ℝ) (H F : Gas) : Gas := fun t x v =>
  H t x v * Real.exp (T / ε ^ 2 - (ε ^ 2)⁻¹ * action ε F t x v)

/-- The remainder R in (5.2). -/
def remainder (ε T : ℝ) (G H F : Gas) : Gas := F - G - pulse ε T H F

/-- Source of the equation for R including its damping, divided by ε². -/
def remainderSource (ε T : ℝ) (G H F : Gas) : Gas := fun t x v =>
  (ε ^ 2)⁻¹ * (Qplus ((F - G) t x) ((F + G) t x) v -
    G t x v * rho (F - G) t x - rho F t x * remainder ε T G H F t x v)

/-- A continuous mild solution in the transported weight. -/
structure Solution (ε T U B : ℝ) (F : Gas) : Prop where
  /-- Joint continuity, including the trace on each characteristic. -/
  continuous : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 U ×ˢ univ)
  /-- Uniform upper bound by the transported envelope. -/
  bound : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ B * envelope ε T t x v
  /-- Integrability of the signed source on every free flight. -/
  integrable : ∀ y v, IntegrableOn (fun s =>
    (ε ^ 2)⁻¹ * Q (F s (freeX ε s y v)) (F s (freeX ε s y v)) v) (Icc 0 U)
  /-- The signed characteristic equation, including its endpoint values. -/
  mild : ∀ t ∈ Icc 0 U, ∀ y v,
    F t (freeX ε t y v) v = F 0 y v + ∫ s in Icc 0 t,
      (ε ^ 2)⁻¹ * Q (F s (freeX ε s y v)) (F s (freeX ε s y v)) v
  /-- Classical transport derivative away from the focusing time. -/
  flow : ∀ t ∈ Icc 0 U, t ≠ T → ∀ y v,
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      ((ε ^ 2)⁻¹ * Q (F t (freeX ε t y v)) (F t (freeX ε t y v)) v) (Icc 0 U) t

/-- Quantitative uniform estimates on perturbing the regular solution G by
a free pulse H of size δ, prior to differentiating the equation. -/
structure Perturbation (ε T U B c δ : ℝ) (bounded : Bool) (G H F : Gas) : Prop
    extends Solution ε T U B F where
  /-- The compensated initial datum (5.1). -/
  initial : ∀ x v, F 0 x v = G 0 x v + Real.exp (T / ε ^ 2) * H 0 x v
  /-- Uniform Gaussian lower bound, allowing colder initial temperatures. -/
  lower : ∀ t ∈ Icc 0 U, ∀ x v, c * thermalTail c v ≤ F t x v
  /-- Strict pointwise positivity, including the terminal slice. -/
  positive : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v
  /-- Smallness of the full perturbation in W. -/
  difference : ∀ t ∈ Icc 0 U, ∀ x v,
    |F t x v - G t x v| ≤ B * δ * envelope ε T t x v
  /-- A fixed positive fraction of H survives in F. -/
  retained : ∀ t ∈ Icc 0 U, ∀ x v, c * H t x v ≤ pulse ε T H F t x v ∧
    pulse ε T H F t x v ≤ F t x v
  /-- Upper bound for A in (5.3). -/
  pulse_bound : ∀ t ∈ Icc 0 U, ∀ x v,
    |pulse ε T H F t x v| ≤ B * δ * narrow ε T decayP t x v
  /-- Improved velocity decay inherited in the bounded-density branch. -/
  improved : bounded = true → ∀ t ∈ Icc 0 U, ∀ x v,
    |pulse ε T H F t x v| ≤ B * δ * narrow ε T (3 + 1 / 512) t x v
  /-- Upper bound for R in (5.3). -/
  remainder_bound : ∀ t ∈ Icc 0 U, ∀ x v,
    |remainder ε T G H F t x v| ≤ B * δ * broad (9 / 2) transportB x v
  /-- Continuity of A. -/
  pulse_continuous : ContinuousOn (fun p : ℝ × Phase => pulse ε T H F p.1 p.2.1 p.2.2)
    (Icc 0 U ×ˢ univ)
  /-- Integrability of the remainder source over every flight. -/
  remainder_integrable : ∀ y v, IntegrableOn (fun s =>
    remainderSource ε T G H F s (freeX ε s y v) v) (Icc 0 U)
  /-- Integral form of (5.4) with zero initial remainder. -/
  remainder_eq : ∀ t ∈ Icc 0 U, ∀ y v,
    remainder ε T G H F t (freeX ε t y v) v =
      ∫ s in Icc 0 t, remainderSource ε T G H F s (freeX ε s y v) v
  /-- Transport derivative in (5.4) before the focus. -/
  remainder_flow : ∀ t ∈ Icc 0 U, t ≠ T → ∀ y v,
    HasDerivWithinAt (fun s => remainder ε T G H F s (freeX ε s y v) v)
      (remainderSource ε T G H F t (freeX ε t y v) v) (Icc 0 U) t

end BoltzmannBlowup.Fluid.Mild
