module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Theorem 1 of *Finite-time singularities for the Boltzmann equation in the periodic box: a kinetic focusing mechanism*

This file gives the standalone definitions of `Challenge.lean`. A function on
`𝕋³ × ℝ³`, with `𝕋³ = ℝ³/ℤ³`, is a function of position and velocity in
Euclidean three-space which is periodic in position for the lattice `ℤ³`.
Integrals over `𝕋³` are integrals over the unit cell `[0,1)³`. The collision
kernel is constant (pseudo-Maxwellian molecules) and the angular measure is
surface area divided by `4π`.

Equation (1.1) is written as a material derivative along free characteristics.
Its integral form on every compact time interval starting at zero defines the
mild solution class. Fourier coefficients use the character
`exp(-2πi(k·x + η·v))`, so the Sobolev weights are `1 + 4π²(|k|² + |η|²)`.
Squared Sobolev norms and `C^{2,α}` norms take values in `[0,∞]`, so finite and
infinite norms are literal. The amplitude `ε` of (1.2) is called `d`.

Theorem 1 (`theo:main`), (1.2) (`eq:data`) and (1.3)–(1.5) (`eq:sing`, `eq:holder`,
`eq:sob`). Main declarations `initialDatum`, `ConservativeMild`, `holderNorm`,
`mixedSobolevSq` and `phaseSobolevSq`.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowupTorusChallenge

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

/-- Euclidean position or velocity space, with its Lebesgue measure. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A density evaluated at time, position and velocity. -/
abbrev Density := ℝ → R3 → R3 → ℝ

/-- The lattice point `k ∈ ℤ³` as a vector of `ℝ³`. -/
def latticePoint (k : Fin 3 → ℤ) : R3 := WithLp.toLp 2 (fun i => (k i : ℝ))

/-- Periodicity in position for the lattice `ℤ³`, so that `f` is a density on `𝕋³ × ℝ³`. -/
def Periodic (f : Density) : Prop :=
  ∀ t x v (k : Fin 3 → ℤ), f t (x + latticePoint k) v = f t x v

/-- The unit cell `[0,1)³`, a fundamental domain of `𝕋³ = ℝ³/ℤ³`. -/
def cell : Set R3 := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

/-- The measure `dx dv` on `𝕋³ × ℝ³`, with the position in the unit cell. -/
def torusMeasure : Measure (R3 × R3) := (volume.restrict cell).prod volume

/-- The Japanese bracket `V` of a velocity. -/
def V (v : R3) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- The algebraic tail `B(V) = V⁻³ L(V)^{-9/10}` with `L(V) = log(e + V)`. -/
def B (v : R3) : ℝ :=
  1 / (V v ^ 3 * Real.log (Real.exp 1 + V v) ^ (9 / 10 : ℝ))

/-- The concentration factor `D(V) = V^{2/3} L(V)^{1/24}`. -/
def D (v : R3) : ℝ :=
  V v ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 + V v) ^ (1 / 24 : ℝ)

/-- The Gaussian rate `A(V) = 1 + D(V)²`. -/
def A (v : R3) : ℝ := 1 + D v ^ 2

/-- The datum (1.2) of amplitude `d`: Gaussian packets about `x = -v` modulo `ℤ³`. -/
def initialDatum (d : ℝ) (x v : R3) : ℝ :=
  ∑' k : Fin 3 → ℤ, d * B v * Real.exp (-(A v * ‖x + v - latticePoint k‖ ^ 2))

/-- An incoming partner velocity and an outgoing relative direction. -/
abbrev Scatter := R3 × Metric.sphere (0 : R3) 1

/-- The measure `dw dσ/(4π)` in the collision integral. -/
def scatteringMeasure : Measure Scatter :=
  (volume : Measure R3).prod
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure R3).toSphere)

/-- The gain integrand `g(v') g(w')` in (1.1) for the constant kernel,
with the two outgoing velocities. -/
def gainFactor (g : R3 → ℝ) (v : R3) (z : Scatter) : ℝ :=
  let w := z.1
  let σ := z.2.val
  let v' := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)
  let w' := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)
  g v' * g w'

/-- Gain `Q⁺(g,g)` on a velocity slice. -/
def gainAt (g : R3 → ℝ) (v : R3) : ℝ :=
  ∫ z, gainFactor g v z ∂scatteringMeasure

/-- The density `ρ_g = ∫ g(w) dw` of a velocity slice. -/
def sliceDensity (g : R3 → ℝ) : ℝ :=
  ∫ w : R3, g w

/-- Right-hand side `Q(g,g) = Q⁺(g,g) - g ρ_g` of (1.1). -/
def collisionAt (g : R3 → ℝ) (v : R3) : ℝ :=
  gainAt g v - g v * sliceDensity g

/-- Both collision integrals exist as absolutely convergent integrals. -/
def FiniteCollision (g : R3 → ℝ) (v : R3) : Prop :=
  Integrable (gainFactor g v) scatteringMeasure ∧ Integrable g

/-- The moment over `𝕋³ × ℝ³` with weight `W` exists absolutely and equals its initial value. -/
def Conserves (d : ℝ) (f : Density) (t : ℝ) (W : R3 → ℝ) : Prop :=
  Integrable (fun z : R3 × R3 => W z.2 * f t z.1 z.2) torusMeasure ∧
  (∫ z : R3 × R3, W z.2 * f t z.1 z.2 ∂torusMeasure) =
    ∫ z : R3 × R3, W z.2 * initialDatum d z.1 z.2 ∂torusMeasure

/-- The integrated equation on the free characteristic from `(y,v)`. The velocity
integrals exist for almost every time, and the gain and the loss are separately
integrable in time. -/
def MildLine (d T : ℝ) (f : Density) (y v : R3) : Prop :=
  (∀ᵐ s ∂volume.restrict (Icc 0 T), FiniteCollision (f s (y + s • v)) v) ∧
  IntegrableOn (fun s => gainAt (f s (y + s • v)) v) (Icc 0 T) ∧
  IntegrableOn (fun s => f s (y + s • v) v * sliceDensity (f s (y + s • v))) (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, f t (y + t • v) v =
    initialDatum d y v + ∫ s in Icc 0 t, collisionAt (f s (y + s • v)) v

/-- Nonnegative conservative mild solutions of (1.1) on `[0,T] × 𝕋³ × ℝ³` with datum (1.2).
We use a measurable representative and impose the equation on almost every characteristic.
The three conservation laws are mass, momentum (one identity per coordinate) and energy. -/
def ConservativeMild (d T : ℝ) (f : Density) : Prop :=
  Measurable (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) ∧
  Periodic f ∧
  (∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v) ∧
  (∀ t ∈ Icc 0 T, Conserves d f t (fun _ => 1) ∧
    (∀ i : Fin 3, Conserves d f t (fun v => v i)) ∧
    Conserves d f t (fun v => ‖v‖ ^ 2)) ∧
  ∀ᵐ z : R3 × R3 ∂volume.prod volume, MildLine d T f z.1 z.2

/-- The spatial Fourier coefficient over the unit cell at fixed velocity. -/
def xCoeff (g : R3 → R3 → ℝ) (k : Fin 3 → ℤ) (v : R3) : ℂ :=
  ∫ x in cell, Complex.exp (-(2 * Real.pi * ⟪latticePoint k, x⟫ : ℝ) * Complex.I) * g x v

/-- The phase Fourier coefficient on `𝕋³ × ℝ³`, a Fourier transform in velocity. -/
def phaseCoeff (g : R3 → R3 → ℝ) (k : Fin 3 → ℤ) (η : R3) : ℂ :=
  ∫ v, Complex.exp (-(2 * Real.pi * ⟪η, v⟫ : ℝ) * Complex.I) * xCoeff g k v

/-- The squared `L²_v H^s_x(𝕋³ × ℝ³)` norm. -/
def mixedSobolevSq (s : ℝ) (g : R3 → R3 → ℝ) : ℝ≥0∞ :=
  ∑' k : Fin 3 → ℤ, ∫⁻ v, ENNReal.ofReal
    ((1 + 4 * Real.pi ^ 2 * ‖latticePoint k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2)

/-- The squared inhomogeneous `H^s(𝕋³ × ℝ³)` norm in `(x,v)`. -/
def phaseSobolevSq (s : ℝ) (g : R3 → R3 → ℝ) : ℝ≥0∞ :=
  ∑' k : Fin 3 → ℤ, ∫⁻ η, ENNReal.ofReal
    ((1 + 4 * Real.pi ^ 2 * (‖latticePoint k‖ ^ 2 + ‖η‖ ^ 2)) ^ s * ‖phaseCoeff g k η‖ ^ 2)

/-- The `C^{2,α}(U)` norm: the suprema of `|g|`, `|Dg|`, `|D²g|` on `U`
plus the `α`-Hölder seminorm of `D²g` on `U`. -/
def holderNorm (α : ℝ) (U : Set R3) (g : R3 → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ U, (‖g x‖ₑ + ‖fderiv ℝ g x‖ₑ + ‖iteratedFDeriv ℝ 2 g x‖ₑ)) +
    ⨆ x ∈ U, ⨆ y ∈ U, ⨆ (_ : x ≠ y),
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ₑ / ENNReal.ofReal (‖x - y‖ ^ α)

/-- Smooth cutoffs on `𝕋³ × ℝ³`: periodic in position, compactly supported in
velocity and equal to one near `(0,0)`. -/
def Cutoff (χ : R3 → R3 → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z : R3 × R3 => χ z.1 z.2) ∧
  (∀ x v (k : Fin 3 → ℤ), χ (x + latticePoint k) v = χ x v) ∧
  (∃ R : ℝ, ∀ x v, R < ‖v‖ → χ x v = 0) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ x v, ‖x‖ < r → ‖v‖ < r → χ x v = 1

end BoltzmannBlowupTorusChallenge
