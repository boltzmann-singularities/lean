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

Analytic periodic data produce solutions which focus at time one and extend as
global conservative mild solutions. A function on `𝕋³ × ℝ³`, with
`𝕋³ = ℝ³/ℤ³`, is a function of position and velocity in Euclidean three-space
which is periodic in position for the lattice `ℤ³`. Integrals over `𝕋³` are
integrals over the unit cell `[0,1)³`. The collision kernel is constant
(pseudo-Maxwellian molecules) and the angular measure is surface area divided by `4π`.

Equation (1.1) is written as a material derivative along free characteristics.
Its integral form on every compact time interval starting at zero defines the
mild solution class. Fourier coefficients use the character
`exp(-2πi(k·x + η·v))`, so the Sobolev weights are `1 + 4π²(|k|² + |η|²)`.
Squared Sobolev norms and `C^{2,α}` norms take values in `[0,∞]`, so finite and
infinite norms are literal. The amplitude `ε` of (1.2) is called `d`.

Theorem 1 (`theo:main`), including (1.3)–(1.5) (`eq:sing`, `eq:holder`, `eq:sob`),
is stated as `periodic_focusing`. The proof of this statement is in `Solution.lean`.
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

/-- **Theorem 1.** There are a threshold `ε₀ > 0`, a numerical constant `C` and for every
time `T` a constant `C_T`, none of them depending on the amplitude, such that for every
amplitude `0 < d ≤ ε₀` the following hold, with `s* = 15/4`.

1. The datum (1.2) is strictly positive, periodic, real analytic, of finite energy and in `H^{s*}`.
2. Its solution is periodic, strictly positive and a conservative mild solution on every
   finite time interval, and the integrated equation holds along every characteristic for
   all times. It is unique almost everywhere among nonnegative conservative mild solutions.
3. The solution is continuous, has finite absolute entropy and is continuous in
   `L¹(V² dx dv)`. On finite time intervals `f ≤ C_T d B(V)` and `∫₀ᵀ ‖ρ_f(t)‖_∞ dt < ∞`.
   Globally `f ≤ C d`.
4. The solution is `C¹` before time one, all its `(x,v)` derivatives through order eight
   are continuous there, both collision integrals converge absolutely at every point, and
   (1.1) holds pointwise along every characteristic.
   It is continuous with values in `H^{s*}` on `[0,2]`.
5. At the origin the density tends to `+∞` and the time derivative tends to `-∞`
   at zero velocity as in (1.3).
6. For every open neighbourhood `U` of `0`, every `1/2 < α < 1`, every cutoff `χ` and
   every `4 < s ≤ 8`, the norms in (1.4) and (1.5) tend to infinity as time tends to one
   from below. They are finite at each earlier time and infinite at time one, the
   latter for all `s > 4`.
7. The endpoint bounds: on `[0,2]` every slice is `C²` in position and its `C^{2,1/2}` norm
   is at most `C d`, uniformly in velocity and time, and `χ f ∈ C([0,2], H⁴)`. -/
theorem periodic_focusing :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, ∃ C_T : ℝ → ℝ, ∀ d : ℝ, 0 < d → d ≤ ε₀ →
    (∀ x v, 0 < initialDatum d x v) ∧
    (∀ x v (k : Fin 3 → ℤ), initialDatum d (x + latticePoint k) v = initialDatum d x v) ∧
    AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum d z.1 z.2) univ ∧
    Integrable (fun z : R3 × R3 => ‖z.2‖ ^ 2 * initialDatum d z.1 z.2) torusMeasure ∧
    phaseSobolevSq (15 / 4) (initialDatum d) < ⊤ ∧
    ∃ f : Density,
      (∀ x v, f 0 x v = initialDatum d x v) ∧
      Periodic f ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v) ∧
      (∀ T : ℝ, 0 ≤ T → ConservativeMild d T f) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ y v, MildLine d T f y v) ∧
      (∀ (T : ℝ) (g : Density), ConservativeMild d T g →
        ∀ᵐ p : ℝ × R3 × R3 ∂(volume.restrict (Icc 0 T)).prod torusMeasure,
          f p.1 p.2.1 p.2.2 = g p.1 p.2.1 p.2.2) ∧
      ContinuousOn (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) ∧
      (∀ t ∈ Ici (0 : ℝ),
        Integrable (fun z : R3 × R3 => f t z.1 z.2 * Real.log (f t z.1 z.2)) torusMeasure) ∧
      (∀ t₀ ∈ Ici (0 : ℝ), Tendsto
        (fun t => ∫ z : R3 × R3, V z.2 ^ 2 * |f t z.1 z.2 - f t₀ z.1 z.2| ∂torusMeasure)
        (𝓝[Ici 0] t₀) (𝓝 0)) ∧
      (∀ T : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ C_T T * d * B v) ∧
      (∀ T : ℝ, ∃ M : ℝ → ℝ, IntegrableOn M (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, t ≠ 1 → ∀ x, sliceDensity (f t x) ≤ M t) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, f t x v ≤ C * d) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 8 (fun z : R3 × R3 => f t z.1 z.2)) ∧
      (∀ j ≤ 8, ContinuousOn (fun p : ℝ × R3 × R3 =>
        iteratedFDeriv ℝ j (fun z : R3 × R3 => f p.1 z.1 z.2) p.2) (Ico 0 1 ×ˢ univ)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision (f t x) v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => f s (y + s • v) v)
        (collisionAt (f t (y + t • v)) v) (Ici 0) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq (15 / 4) (f t) < ⊤) ∧
      (∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
        (fun t => phaseSobolevSq (15 / 4) (fun x v => f t x v - f t₀ x v))
        (𝓝[Icc 0 2] t₀) (𝓝 0)) ∧
      Tendsto (fun t => sliceDensity (f t 0)) (𝓝[<] 1) atTop ∧
      Tendsto (fun t => deriv (fun s => f s 0 0) t) (𝓝[<] 1) atBot ∧
      (∀ U : Set R3, IsOpen U → (0 : R3) ∈ U → ∀ α : ℝ, 1 / 2 < α → α < 1 →
        Tendsto (fun t => holderNorm α U (fun x => f t x 0)) (𝓝[<] 1) (𝓝 ⊤) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, holderNorm α U (fun x => f t x 0) < ⊤) ∧
        holderNorm α U (fun x => f 1 x 0) = ⊤) ∧
      (∀ χ : R3 → R3 → ℝ, Cutoff χ →
        (∀ s : ℝ, 4 < s → s ≤ 8 →
          Tendsto (fun t => mixedSobolevSq s (fun x v => χ x v * f t x v)) (𝓝[<] 1) (𝓝 ⊤) ∧
          ∀ t ∈ Ico (0 : ℝ) 1, mixedSobolevSq s (fun x v => χ x v * f t x v) < ⊤) ∧
        ∀ s : ℝ, 4 < s → mixedSobolevSq s (fun x v => χ x v * f 1 x v) = ⊤) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ v, ContDiff ℝ 2 (fun x => f t x v) ∧
        holderNorm (1 / 2) univ (fun x => f t x v) ≤ ENNReal.ofReal (C * d)) ∧
      (∀ χ : R3 → R3 → ℝ, Cutoff χ →
        (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * f t x v) < ⊤) ∧
        ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
          (fun t => phaseSobolevSq 4 (fun x v => χ x v * (f t x v - f t₀ x v)))
          (𝓝[Icc 0 2] t₀) (𝓝 0)) := by
  sorry

end BoltzmannBlowupTorusChallenge
