module

public import BoltzmannBlowup.Torus.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Analytic.Basic

/-!
# Theorem 1 of the periodic paper: the statement

This file states Theorem 1 (`theo:main`) of *Finite-time singularities for
the Boltzmann equation in the periodic box* as the proposition
`TorusTheorem`, proved as `torusTheorem` in `Torus/Main.lean`. The
singularity `eq:sing` (1.3) and the regularity losses `eq:holder` (1.4) and
`eq:sob` (1.5) are separate clauses of `Solution`.

Conventions.
* Functions on `𝕋³ × ℝ³` are `ℤ³`-periodic functions on `ℝ³ × ℝ³`; integrals
  over `𝕋³` are over the unit cell `cell` (see `Defs.lean`).
* Fourier coefficients use the character `exp(-2πi(k·x + η·v))`, so the
  Sobolev weights are `1 + 4π²(|k|² + |η|²)`. Sobolev norms are squared and
  take values in `ℝ≥0∞`, so "finite" and "infinite" are literal.
* `holderNorm α U g` is the `C^{2,α}(U)` norm of `g : ℝ³ → ℝ` on a set `U`,
  also in `ℝ≥0∞`.
* The amplitude `ε` of the paper is `d`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The spatial Fourier coefficient of a function on `𝕋³ × ℝ³` at fixed velocity. -/
def xCoeff (g : Vel → Vel → ℝ) (k : Lattice) (v : Vel) : ℂ :=
  ∫ x in cell, Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) * g x v

/-- The phase-space Fourier coefficient on `𝕋³ × ℝ³`. -/
def phaseCoeff (g : Vel → Vel → ℝ) (k : Lattice) (η : Vel) : ℂ :=
  ∫ v, Complex.exp (-(2 * Real.pi * ⟪η, v⟫ : ℝ) * Complex.I) * xCoeff g k v

/-- The squared `L²_v H^s_x(𝕋³ × ℝ³)` norm. -/
def mixedSobolevSq (s : ℝ) (g : Vel → Vel → ℝ) : ℝ≥0∞ :=
  ∑' k : Lattice, ∫⁻ v, ENNReal.ofReal
    ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ s * ‖xCoeff g k v‖ ^ 2)

/-- The squared inhomogeneous `H^s(𝕋³ × ℝ³)` norm in `(x,v)`. -/
def phaseSobolevSq (s : ℝ) (g : Vel → Vel → ℝ) : ℝ≥0∞ :=
  ∑' k : Lattice, ∫⁻ η, ENNReal.ofReal
    ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ s * ‖phaseCoeff g k η‖ ^ 2)

/-- The `C^{2,α}(U)` norm: the suprema of `|g|`, `|Dg|`, `|D²g|` on `U`
plus the `α`-Hölder seminorm of `D²g` on `U`. -/
def holderNorm (α : ℝ) (U : Set Vel) (g : Vel → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ U, (‖g x‖ₑ + ‖fderiv ℝ g x‖ₑ + ‖iteratedFDeriv ℝ 2 g x‖ₑ)) +
    ⨆ x ∈ U, ⨆ y ∈ U, ⨆ (_ : x ≠ y),
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ₑ / ENNReal.ofReal (‖x - y‖ ^ α)

/-- Smooth phase cutoffs on `𝕋³ × ℝ³`: periodic in position, compactly
supported in velocity and equal to one near `(0,0)`. -/
structure Cutoff (χ : Vel → Vel → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ (fun z : Vel × Vel => χ z.1 z.2)
  /-- A function on the torus in position. -/
  periodic : ∀ x v (k : Lattice), χ (x + lat k) v = χ x v
  /-- Compact support in velocity. -/
  support : ∃ R : ℝ, ∀ x v, R < ‖v‖ → χ x v = 0
  /-- Equal to one near the origin. -/
  one : ∃ r : ℝ, 0 < r ∧ ∀ x v, ‖x‖ < r → ‖v‖ < r → χ x v = 1

/-- The phase slice of `f` at time `t`. -/
def slice (f : Gas) (t : ℝ) : Vel → Vel → ℝ := f t

/-- The critical Sobolev exponent `s* = 15/4`. -/
def sStar : ℝ := 15 / 4

/-- Properties of the datum (1.2) in Theorem 1. -/
structure DatumProperties (d : ℝ) : Prop where
  /-- Strict positivity. -/
  positive : ∀ x v, 0 < datum d x v
  /-- Periodicity. -/
  periodic : ∀ x v (k : Lattice), datum d (x + lat k) v = datum d x v
  /-- Real analyticity. -/
  analytic : AnalyticOnNhd ℝ (fun z : Vel × Vel => datum d z.1 z.2) univ
  /-- Finite energy. -/
  energy : Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * datum d z.1 z.2) phase
  /-- Membership in `H^{s*}`. -/
  sobolev : phaseSobolevSq sStar (datum d) < ⊤

/-- The solution clauses of Theorem 1 for a representative `f` with datum (1.2).
The constant `C` of the `C^{2,1/2}` bound and the constants `C_T` of the
profile bound are parameters, so that `TorusTheorem` can choose them before the
amplitude `d`. -/
structure Solution (d C : ℝ) (C_T : ℝ → ℝ) (f : Gas) : Prop where
  /-- Initial values. -/
  initial : ∀ x v, f 0 x v = datum d x v
  /-- A function on the torus. -/
  periodic : Periodic f
  /-- Strict positivity for all times. -/
  positive : ∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v
  /-- Global conservative mild solution. -/
  mild : ∀ T : ℝ, 0 ≤ T → ConservativeMildOn d T f
  /-- The integrated equation along every characteristic for all times. -/
  lines : ∀ T : ℝ, 0 ≤ T → ∀ z : Vel × Vel, MildLine d T f z
  /-- Uniqueness a.e. among non-negative conservative mild solutions. -/
  unique : ∀ (T : ℝ) (g : Gas), ConservativeMildOn d T g →
    ∀ᵐ p ∂(volume.restrict (Icc 0 T)).prod phase, f p.1 p.2.1 p.2.2 = g p.1 p.2.1 p.2.2
  /-- Continuity on `[0,∞) × 𝕋³ × ℝ³`. -/
  continuous : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ)
  /-- Finite absolute entropy. -/
  entropy : ∀ t ∈ Ici (0 : ℝ), Integrable (fun z : Vel × Vel => f t z.1 z.2 * Real.log (f t z.1 z.2)) phase
  /-- Continuity in `L¹(V² dx dv)`. -/
  weighted : ∀ t₀ ∈ Ici (0 : ℝ), Tendsto
    (fun t => ∫ z, bracket z.2 ^ 2 * |f t z.1 z.2 - f t₀ z.1 z.2| ∂phase) (𝓝[Ici 0] t₀) (𝓝 0)
  /-- `f ≤ C_T ε B(V)` on finite time intervals. -/
  profile : ∀ T : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ C_T T * d * B v
  /-- `∫₀ᵀ ‖ρ_f(t)‖_∞ dt < ∞`. The bound is imposed off the focusing time,
  where the density is infinite at the lattice points. -/
  densityL1 : ∀ T : ℝ, ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, t ≠ 1 → ∀ x, ρ f t x ≤ M t
  /-- `f ∈ C¹([0,1) × 𝕋³ × ℝ³)`. -/
  c1 : ContDiffOn ℝ 1 (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ)
  /-- All `(x,v)` derivatives through order eight are continuous before time one. -/
  phaseDerivatives : (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : Vel × Vel => f t z.1 z.2)) ∧
    ∀ j ≤ 8, ContinuousOn (fun p : ℝ × Vel × Vel =>
      iteratedFDeriv ℝ j (fun z : Vel × Vel => f p.1 z.1 z.2) p.2) (Ico 0 1 ×ˢ univ)
  /-- Before time one both collision integrals converge absolutely at every point. -/
  collisions : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
    Integrable (gainTerm κ (f t x) (f t x) v) collisionMeasure ∧ Integrable (f t x)
  /-- The equation holds pointwise before time one. -/
  pointwise : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y v,
    HasDerivWithinAt (fun s => f s (y + s • v) v) (collisionRhs κ f t (y + t • v) v) (Ici 0) t
  /-- Continuity with values in `H^{s*}` on `[0,2]`. -/
  sobolevContinuous : (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq sStar (f t) < ⊤) ∧
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => phaseSobolevSq sStar (f t - f t₀)) (𝓝[Icc 0 2] t₀) (𝓝 0)
  /-- (1.3): the density and the time derivative at the origin. -/
  breakdown : Tendsto (fun t => ρ f t 0) (𝓝[<] 1) atTop ∧
    Tendsto (fun t => deriv (fun s => f s 0 0) t) (𝓝[<] 1) atBot
  /-- (1.4): loss of `C^{2,α}` regularity at zero velocity, finite before
  time one and infinite at time one. -/
  holder : ∀ U : Set Vel, IsOpen U → (0 : Vel) ∈ U → ∀ α : ℝ, 1 / 2 < α → α < 1 →
    Tendsto (fun t => holderNorm α U (fun x => f t x 0)) (𝓝[<] 1) (𝓝 ⊤) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, holderNorm α U (fun x => f t x 0) < ⊤) ∧
    holderNorm α U (fun x => f 1 x 0) = ⊤
  /-- (1.5): loss of `L²_v H^s_x` regularity after localisation, finite before
  time one, infinite at time one for every `s > 4`. -/
  sobolev : ∀ χ, Cutoff χ →
    (∀ s : ℝ, 4 < s → s ≤ 8 →
      Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * f t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, mixedSobolevSq s (fun x v => χ x v * f t x v) < ⊤) ∧
    ∀ s : ℝ, 4 < s → mixedSobolevSq s (fun x v => χ x v * f 1 x v) = ⊤
  /-- The endpoint `C^{2,1/2}` bound, uniformly in velocity on `[0,2]`: each slice is
`C²` in position and its `C^{2,1/2}` norm is at most `C ε`. -/
  holderEndpoint : ∀ t ∈ Icc (0 : ℝ) 2, ∀ v, ContDiff ℝ 2 (fun x => f t x v) ∧
    holderNorm (1 / 2) univ (fun x => f t x v) ≤ ENNReal.ofReal (C * d)
  /-- The endpoint `χ f ∈ C([0,2], H⁴)`. -/
  sobolevEndpoint : ∀ χ, Cutoff χ →
    (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * f t x v) < ⊤) ∧
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
      (fun t => phaseSobolevSq 4 (fun x v => χ x v * (f t x v - f t₀ x v))) (𝓝[Icc 0 2] t₀) (𝓝 0)

/-- Theorem 1 of the periodic paper: a threshold `ε₀`, a numerical constant `C`,
constants `C_T` for each time `T`, and for every `0 < ε ≤ ε₀` the datum
properties and a solution with `sup f ≤ C ε`. The constants do not depend on
`ε`. -/
def TorusTheorem : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, ∃ C_T : ℝ → ℝ, ∀ d : ℝ, 0 < d → d ≤ ε₀ →
    DatumProperties d ∧ ∃ f : Gas, Solution d C C_T f ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x v, f t x v ≤ C * d

end BoltzmannBlowup.Torus
