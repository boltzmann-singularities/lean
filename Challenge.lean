module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kinetic focusing for the Boltzmann equation with cutoff soft potentials

Theorem 1 (`theo:main`) of the manuscript dated 16 December 2026,
equations (1.1)–(1.4). These definitions use only Mathlib. In particular,
the gain uses the supplied angular density itself. The proof in
`Solution.lean` establishes that its symmetrisation leaves the equation
unchanged. We demand integrability in addition to identities for real
Bochner integrals. The Sobolev weights use the Fourier convention with
2π in the exponential, an equivalent inhomogeneous norm.
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoftChallenge

open Set MeasureTheory Filter Topology
open scoped FourierTransform ContDiff RealInnerProductSpace

/-- Euclidean position or velocity space, with its Lebesgue measure. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A density evaluated at time, position and velocity. -/
abbrev Density := ℝ → R3 → R3 → ℝ

/-- The algebraic decay exponent `p` in (1.2). -/
def tailPower (γ : ℝ) : ℝ := 3 + γ

/-- The concentration exponent `a` in (1.2). -/
def widthPower (γ : ℝ) : ℝ := (2 - γ) / 3

/-- The phase Sobolev order `s*` of the initial data. -/
def sobolevOrder (γ : ℝ) : ℝ := (tailPower γ + 2) / (2 * widthPower γ)

/-- The first integer `m` strictly greater than `ℓγ = 1 + 1/a`. -/
def derivativeOrder (γ : ℝ) : ℕ := ⌊1 + 1 / widthPower γ⌋₊ + 1

/-- The Japanese bracket of a velocity. -/
def V (v : R3) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- The algebraic tail `B(V)` with its logarithmic correction. -/
def B (γ : ℝ) (v : R3) : ℝ :=
  1 / (V v ^ tailPower γ * Real.log (Real.exp 1 + V v) ^ (9 / 10 : ℝ))

/-- The concentration factor `D(V)` of the Gaussian. -/
def D (γ : ℝ) (v : R3) : ℝ :=
  V v ^ widthPower γ * Real.log (Real.exp 1 + V v) ^ (1 / 24 : ℝ)

/-- The datum (1.2) of amplitude `d`, concentrated about `x = -v`. -/
def initialDatum (γ d : ℝ) (x v : R3) : ℝ :=
  d * B γ v * Real.exp (-((1 + D γ v ^ 2) * ‖x + v‖ ^ 2))

/-- The six-dimensional Fourier transform, first in position and then in velocity. -/
def phaseTransform (g : R3 × R3 → ℝ) (p : R3 × R3) : ℂ :=
  𝓕 (fun v => 𝓕 (fun x => (g (x, v) : ℂ)) p.1) p.2

/-- Fourier multiplier in the square of the inhomogeneous `H^s` norm. -/
def normWeight (s : ℝ) (p : R3 × R3) : ℝ :=
  (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ s

/-- Phase `H^s` membership for finite-mass densities, using the classical Fourier integral. -/
def MemSobolev (s : ℝ) (g : R3 × R3 → ℝ) : Prop :=
  Integrable g (volume.prod volume) ∧ MemLp g 2 (volume.prod volume) ∧
  Integrable (fun p => normWeight s p * ‖phaseTransform g p‖ ^ 2) (volume.prod volume)

/-- Continuity into `H^s` on `[0,1)`, expressed by convergence of squared distances to zero. -/
def ContinuousSobolev (s : ℝ) (f : Density) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, MemSobolev s (fun z => f t z.1 z.2)) ∧
  ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun u => ∫ p, normWeight s p *
    ‖phaseTransform (fun z => f u z.1 z.2) p - phaseTransform (fun z => f t z.1 z.2) p‖ ^ 2
      ∂volume.prod volume) (𝓝[Ico 0 1] t) (𝓝 0)

/-- An explicit ε₀ in Theorem 1, depending only on the exponent and
the time horizon. For γ > −2 the formula is independent of T. -/
def amplitude (γ T : ℝ) : ℝ :=
  let p := tailPower γ
  let δ := if -2 < γ then 1 else min 1 p / 2
  let A := if -2 < γ then Real.sqrt Real.pi else max 2 T + Real.sqrt Real.pi
  let C := fun a b : ℝ => 4 * Real.pi * (1 / a + 1 / b)
  (1 / 16) / (32 * A * (8 * C (p - δ) δ + 16 * C (3 - p) δ))

/-- The requested time interval. -/
def times (γ T : ℝ) : Set ℝ := {t | 0 ≤ t ∧ (-2 < γ ∨ t ≤ T)}

/-- Squared norm density for the spatial Sobolev norm in (1.4). -/
def spatialNormDensity (s : ℝ) (g : R3 × R3 → ℂ) (p : R3 × R3) : ℝ :=
  (1 + ‖p.1‖ ^ 2) ^ s * ‖𝓕 (fun x => g (x, p.2)) p.1‖ ^ 2

/-- For the cutoff χ the mixed norm is finite before time one, with
infinite upper limit as time tends to one from below. -/
def MixedLoss (f : Density) (s : ℝ) (χ : R3 × R3 → ℂ) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1,
    Integrable (spatialNormDensity s (fun z => χ z * (f t z.1 z.2 : ℂ))) (volume.prod volume)) ∧
  limsup (fun t => ENNReal.ofReal (Real.sqrt (∫ p,
    spatialNormDensity s (fun z => χ z * (f t z.1 z.2 : ℂ)) p ∂volume.prod volume)))
    (𝓝[<] (1 : ℝ)) = ⊤

/-- An incoming partner velocity and an outgoing relative direction. -/
abbrev Scatter := R3 × Metric.sphere (0 : R3) 1

/-- The measure `dw dσ/(4π)` in the collision integral. -/
def scatteringMeasure : Measure Scatter :=
  (volume : Measure R3).prod
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure R3).toSphere)

/-- The original gain integrand with angular density b, before symmetrisation. -/
def gainFactor (γ : ℝ) (b : ℝ → ℝ) (g : R3 → ℝ) (v : R3) (z : Scatter) : ℝ :=
  let w := z.1
  let σ := z.2.val
  let e := ‖v - w‖⁻¹ • (v - w)
  let v' := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)
  let w' := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)
  ‖v - w‖ ^ γ * b ⟪e, σ⟫ * (g v' * g w')

/-- Gain `Q⁺(g,g)` on a velocity slice. -/
def gainAt (γ : ℝ) (b : ℝ → ℝ) (g : R3 → ℝ) (v : R3) : ℝ :=
  ∫ z, gainFactor γ b g v z ∂scatteringMeasure

/-- Collision frequency `ν_g` on a velocity slice. -/
def frequencyAt (γ : ℝ) (g : R3 → ℝ) (v : R3) : ℝ :=
  ∫ w : R3, ‖v - w‖ ^ γ * g w

/-- Right-hand side of (1.1). -/
def collisionAt (γ : ℝ) (b : ℝ → ℝ) (g : R3 → ℝ) (v : R3) : ℝ :=
  gainAt γ b g v - g v * frequencyAt γ g v

/-- Both collision integrals exist as absolutely convergent integrals. -/
def FiniteCollision (γ : ℝ) (b : ℝ → ℝ) (g : R3 → ℝ) (v : R3) : Prop :=
  Integrable (gainFactor γ b g v) scatteringMeasure ∧
  Integrable (fun w : R3 => ‖v - w‖ ^ γ * g w)

/-- The moment with weight `W` exists absolutely and equals its initial value. -/
def Conserves (γ d : ℝ) (f : Density) (t : ℝ) (W : R3 → ℝ) : Prop :=
  Integrable (fun z : R3 × R3 => W z.2 * f t z.1 z.2) (volume.prod volume) ∧
  (∫ z : R3 × R3, W z.2 * f t z.1 z.2 ∂volume.prod volume) =
    ∫ z : R3 × R3, W z.2 * initialDatum γ d z.1 z.2 ∂volume.prod volume

/-- The integrated equation with datum (1.2) along a characteristic.
Velocity integrals converge absolutely almost everywhere in time.
The full gain and loss are separately integrable in time. -/
def MildLine (γ d T : ℝ) (b : ℝ → ℝ) (f : Density) (y v : R3) : Prop :=
  (∀ᵐ s ∂volume.restrict (Icc 0 T), FiniteCollision γ b (f s (y + s • v)) v) ∧
  IntegrableOn (fun s => gainAt γ b (f s (y + s • v)) v) (Icc 0 T) ∧
  IntegrableOn (fun s => f s (y + s • v) v * frequencyAt γ (f s (y + s • v)) v) (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, f t (y + t • v) v =
    initialDatum γ d y v + ∫ s in Icc 0 t, collisionAt γ b (f s (y + s • v)) v

/-- The conservative mild equation with all three conservation laws.
The constructed representative satisfies the equation on every line. -/
def ConservativeMild (γ d T : ℝ) (b : ℝ → ℝ) (f : Density) : Prop :=
  Measurable (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) ∧
  (∀ t ∈ Icc 0 T, Conserves γ d f t (fun _ => 1) ∧
    (∀ i : Fin 3, Conserves γ d f t (fun v => v i)) ∧
    Conserves γ d f t (fun v => ‖v‖ ^ 2)) ∧
  ∀ y v, MildLine γ d T b f y v

/-- Nonnegative mass-preserving competitors, with the equation on almost
all lines. Neither joint measurability nor an upper bound is imposed. -/
def MildCompetitor (γ d T : ℝ) (b : ℝ → ℝ) (g : Density) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ᵐ z : R3 × R3 ∂volume.prod volume, 0 ≤ g t z.1 z.2) ∧
  (∀ t ∈ Icc 0 T, Conserves γ d g t (fun _ => 1)) ∧
  ∀ᵐ z : R3 × R3 ∂volume.prod volume, MildLine γ d T b g z.1 z.2

/-- Finite mass, kinetic energy, spatial second moment and absolute entropy at time `t`. -/
def FiniteMoments (f : Density) (t : ℝ) : Prop :=
  let g := fun z : R3 × R3 => f t z.1 z.2
  Integrable g (volume.prod volume) ∧
  Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
  Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
  Integrable (fun z => g z * Real.log (g z)) (volume.prod volume)

/-- All three conclusions about singularities for the same representative,
including the literal one-sided upper limit in (1.4). -/
def Singularities (γ : ℝ) (f : Density) : Prop :=
  Tendsto (fun t => frequencyAt γ (f t 0) 0) (𝓝[<] 1) atTop ∧
  Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] (1 : ℝ)) atBot ∧
  Tendsto (fun t => ∫ w : R3, f t 0 w) (𝓝[<] 1) atTop ∧
  (∀ U ∈ 𝓝 ((1 : ℝ), (0 : R3)), ∀ M : ℝ,
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : R3, (t, x) ∈ U ∧
      M < |iteratedFDeriv ℝ (derivativeOrder γ) (fun y => f t y 0) x
        (fun _ => EuclideanSpace.single (0 : Fin 3) 1)|) ∧
  ∀ χ : R3 × R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ z in 𝓝 (0 : R3 × R3), χ z = 1) →
    ∀ s : ℝ, 1 + 1 / widthPower γ + 3 / 2 < s → MixedLoss f s χ

/-- The solution of Theorem 1, with positivity and continuity on the
whole interval and one-sided time derivatives at the initial endpoint.
For γ > −2 the interval is the entire future half-line. -/
def SolutionOn (γ d T : ℝ) (b : ℝ → ℝ) (f : Density) : Prop :=
  (∀ x v, f 0 x v = initialDatum γ d x v) ∧
  ContinuousOn (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (times γ T ×ˢ univ) ∧
  (∀ t ∈ times γ T, (∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * B γ v) ∧
    FiniteMoments f t ∧ (t ≠ 1 → ∀ x v, FiniteCollision γ b (f t x) v)) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) ∧
  ContinuousSobolev (sobolevOrder γ) f ∧
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
    derivWithin (fun s => f s x v) (Ico 0 1) t + ⟪v, gradient (fun y => f t y v) x⟫ =
      collisionAt γ b (f t x) v) ∧
  (∀ L ∈ times γ T, ConservativeMild γ d L b f ∧
    ∀ g : Density, MildCompetitor γ d L b g → ∀ t ∈ Icc 0 L,
      (fun z : R3 × R3 => f t z.1 z.2) =ᵐ[volume.prod volume] (fun z => g t z.1 z.2)) ∧
  Singularities γ f

/-- **Theorem 1.** For all cutoff soft potentials the explicit positive
amplitude threshold is uniform in the scattering law. The analytic
datum (1.2) gives a positive continuous conservative mild solution of
(1.1), unique among nonnegative mass-preserving mild solutions. It is
smooth and continuous in the critical phase Sobolev space on [0,1).
The singularities (1.3) and (1.4) hold for this same solution.
The range γ > −2 allows T = ∞. The nonzero angular
integral implies Lebesgue integrability on the cosine interval. -/
theorem finite_time_focusing (γ : ℝ) (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) (hT : 1 < T) :
    0 < amplitude γ T ∧
    (-2 < γ → ∀ U : ℝ, amplitude γ T = amplitude γ U) ∧
    ∀ b : ℝ → ℝ, (∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), 0 ≤ b μ) →
    (∫ μ in Icc (-1 : ℝ) 1, b μ) = 2 → ∀ d : ℝ, 0 < d → d ≤ amplitude γ T →
      (∀ x v, 0 < initialDatum γ d x v) ∧
      AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      ∃ f : Density, SolutionOn γ d T b f := by
  sorry

end BoltzmannSoftChallenge
