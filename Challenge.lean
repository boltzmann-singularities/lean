module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 1 and Remarks 2–3 of *Finite-time singularities for the Boltzmann equation in the whole space: a kinetic focusing mechanism*

Analytic data produce solutions which focus at time one and extend as conservative
mild solutions. Positions and velocities belong to Euclidean three-space.
We take the angular measure to be surface area divided by `4π` and use the kernel
`‖v - w‖ ^ γ` including the value `1` at `v = w` when `γ = 0`.

Equation (1.1) is written as a material derivative along free characteristics.
Its integral form on every compact time interval starting at zero defines the
mild solution class. The Fourier transform in the phase Sobolev norms uses
Mathlib's convention with `2π` in the exponential. The mixed Sobolev loss
(1.4) concerns this same solution at every cutoff and exponent. Remark 3
uses pointwise suprema and nonnegative extended integrals in (1.5). The
constants in (1.6) are chosen before the kernel and the amplitude.

Theorem 1 (`theo:main`) and Remarks 2–3 (`rem:sobolev`, `rem:schwartz`) are combined in
`finite_time_focusing`. The proof of this statement is in `Solution.lean`.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowupChallenge

open Set MeasureTheory Filter Topology
open scoped FourierTransform ContDiff

/-- Euclidean position or velocity space, with its Lebesgue measure. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A density evaluated at time, position and velocity. -/
abbrev Density := ℝ → R3 → R3 → ℝ

/-- The algebraic decay exponent `p` in (1.2). -/
def tailPower (γ : ℝ) : ℝ := 3 + γ

/-- The concentration exponent `a` in (1.2). -/
def widthPower (γ : ℝ) : ℝ := (2 - γ) / 3

/-- The phase Sobolev order `sγ` of the initial data. -/
def sobolevOrder (γ : ℝ) : ℝ := 3 / 2 + (3 + 2 * γ) / (2 * widthPower γ)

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

/-- Inhomogeneous phase Sobolev norm, used on densities satisfying `MemSobolev`. -/
def phaseNorm (s : ℝ) (g : R3 × R3 → ℝ) : ℝ :=
  Real.sqrt (∫ p, normWeight s p * ‖phaseTransform g p‖ ^ 2 ∂volume.prod volume)

/-- Squared norm density for `L²_v H^s_x`, with ξ and v as the integration variables. -/
def spatialNormDensity (s : ℝ) (g : R3 × R3 → ℝ) (p : R3 × R3) : ℝ :=
  (1 + ‖p.1‖ ^ 2) ^ s * ‖𝓕 (fun x => (g (x, p.2) : ℂ)) p.1‖ ^ 2

/-- For the cutoff χ (also allowing χ = 1), the mixed norm is finite at every
time before one and has infinite upper limit as time tends to one from below. -/
def MixedLoss (f : Density) (s : ℝ) (χ : R3 × R3 → ℝ) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, Integrable (spatialNormDensity s (fun z => χ z * f t z.1 z.2))
    (volume.prod volume)) ∧
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
    M < Real.sqrt (∫ p, spatialNormDensity s (fun z => χ z * f t z.1 z.2) p ∂volume.prod volume)

/-- The spatial threshold ℓγ + 3/2 in Remark 2. -/
def mixedThreshold (γ : ℝ) : ℝ := 1 + 1 / widthPower γ + 3 / 2

/-- Restriction to the first spatial coordinate axis at velocity zero. -/
def axisTrace (f : Density) (t r : ℝ) : ℝ :=
  f t (EuclideanSpace.single (0 : Fin 3) r) 0

/-- An incoming partner velocity and an outgoing relative direction. -/
abbrev Scatter := R3 × Metric.sphere (0 : R3) 1

/-- The measure `dw dσ/(4π)` in the collision integral. -/
def scatteringMeasure : Measure Scatter :=
  (volume : Measure R3).prod
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure R3).toSphere)

/-- The gain integrand `|v-w|^γ g(v') g(w')` in (1.1), with the two outgoing velocities. -/
def gainFactor (γ : ℝ) (g : R3 → ℝ) (v : R3) (z : Scatter) : ℝ :=
  let w := z.1
  let σ := z.2.val
  let v' := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)
  let w' := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)
  ‖v - w‖ ^ γ * (g v' * g w')

/-- Gain `Q⁺(g,g)` on a velocity slice. -/
def gainAt (γ : ℝ) (g : R3 → ℝ) (v : R3) : ℝ :=
  ∫ z, gainFactor γ g v z ∂scatteringMeasure

/-- Collision frequency `ν_g` on a velocity slice. -/
def frequencyAt (γ : ℝ) (g : R3 → ℝ) (v : R3) : ℝ :=
  ∫ w : R3, ‖v - w‖ ^ γ * g w

/-- Right-hand side of (1.1). -/
def collisionAt (γ : ℝ) (g : R3 → ℝ) (v : R3) : ℝ :=
  gainAt γ g v - g v * frequencyAt γ g v

/-- Both collision integrals exist as absolutely convergent integrals. -/
def FiniteCollision (γ : ℝ) (g : R3 → ℝ) (v : R3) : Prop :=
  Integrable (gainFactor γ g v) scatteringMeasure ∧
  Integrable (fun w : R3 => ‖v - w‖ ^ γ * g w)

/-- The moment with weight `W` exists absolutely and equals its initial value. -/
def Conserves (γ d : ℝ) (f : Density) (t : ℝ) (W : R3 → ℝ) : Prop :=
  Integrable (fun z : R3 × R3 => W z.2 * f t z.1 z.2) (volume.prod volume) ∧
  (∫ z : R3 × R3, W z.2 * f t z.1 z.2 ∂volume.prod volume) =
    ∫ z : R3 × R3, W z.2 * initialDatum γ d z.1 z.2 ∂volume.prod volume

/-- The integrated equation on a free characteristic from `(y,v)`, including
separate time integrability of the gain and the loss. -/
def MildBalance (γ d T : ℝ) (f : Density) (y v : R3) : Prop :=
  IntegrableOn (fun s => gainAt γ (f s (y + s • v)) v) (Icc 0 T) ∧
  IntegrableOn (fun s => f s (y + s • v) v * frequencyAt γ (f s (y + s • v)) v) (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, f t (y + t • v) v =
    initialDatum γ d y v + ∫ s in Icc 0 t, collisionAt γ (f s (y + s • v)) v

/-- The constructed solution has absolutely convergent velocity integrals along
almost every free line for almost every time. -/
def MildLine (γ d T : ℝ) (f : Density) (y v : R3) : Prop :=
  (∀ᵐ s ∂volume.restrict (Icc 0 T), FiniteCollision γ (f s (y + s • v)) v) ∧
  MildBalance γ d T f y v

/-- Nonnegative conservative mild solutions on `[0,T]`. We use a measurable representative
and impose the equation on almost every characteristic. The three conservation laws are
mass, momentum (one identity per coordinate) and energy. -/
def ConservativeMild (γ d T : ℝ) (f : Density) : Prop :=
  Measurable (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) ∧
  (∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v) ∧
  (∀ t ∈ Icc 0 T, Conserves γ d f t (fun _ => 1) ∧
    (∀ i : Fin 3, Conserves γ d f t (fun v => v i)) ∧
    Conserves γ d f t (fun v => ‖v‖ ^ 2)) ∧
  ∀ᵐ z : R3 × R3 ∂volume.prod volume, MildLine γ d T f z.1 z.2

/-- The uniqueness class on a compact slab. Nonnegativity holds up to phase
null sets on each slice. No joint measurability or pointwise upper bound is
imposed. Absolute convergence of the velocity integrals for almost every
time on almost every line follows from the moments and the integrated equation. -/
def MildCompetitor (γ d T : ℝ) (g : Density) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ᵐ z : R3 × R3 ∂volume.prod volume, 0 ≤ g t z.1 z.2) ∧
  (∀ t ∈ Icc 0 T, Conserves γ d g t (fun _ => 1) ∧
    (∀ i : Fin 3, Conserves γ d g t (fun v => v i)) ∧
    Conserves γ d g t (fun v => ‖v‖ ^ 2)) ∧
  ∀ᵐ z : R3 × R3 ∂volume.prod volume, MildBalance γ d T g z.1 z.2

/-- Finite mass, kinetic energy, spatial second moment and absolute entropy at time `t`. -/
def FiniteMoments (f : Density) (t : ℝ) : Prop :=
  let g := fun z : R3 × R3 => f t z.1 z.2
  Integrable g (volume.prod volume) ∧
  Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
  Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
  Integrable (fun z => g z * Real.log (g z)) (volume.prod volume)

/-- The transported Gaussian envelope of Remark 3 and (2.2). -/
def gaussianEnvelope (γ t : ℝ) (x v : R3) : ℝ :=
  B γ v * Real.exp (-‖x + (1 - t) • v‖ ^ 2)

/-- Continuous initial data in the class of Remark 3. -/
def Admissible (γ d : ℝ) (g : R3 → R3 → ℝ) : Prop :=
  Continuous (fun z : R3 × R3 => g z.1 z.2) ∧
    ∀ x v, 0 ≤ g x v ∧ g x v ≤ d * gaussianEnvelope γ 0 x v

/-- The solution selected for a general datum. The velocity integrals are required
away from time one and the equation uses separate integrable time terms on every line. -/
def GlobalMild (γ d : ℝ) (g : R3 → R3 → ℝ) (f : Density) : Prop :=
  Measurable (fun z : ℝ × R3 × R3 => f z.1 z.2.1 z.2.2) ∧
  ContinuousOn (fun z : ℝ × R3 × R3 => f z.1 z.2.1 z.2.2) (Ici 0 ×ˢ univ) ∧
  (∀ t ≥ 0, ∀ x v, 0 ≤ f t x v ∧ f t x v ≤ 2 * d * gaussianEnvelope γ t x v) ∧
  (∀ t ≥ 0, t ≠ 1 → ∀ x v, FiniteCollision γ (f t x) v) ∧
  ∀ T ≥ (0 : ℝ), ∀ y v,
    IntegrableOn (fun s => gainAt γ (f s (y + s • v)) v) (Icc 0 T) ∧
    IntegrableOn (fun s => f s (y + s • v) v * frequencyAt γ (f s (y + s • v)) v) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, f t (y + t • v) v =
      g y v + ∫ s in Icc 0 t, collisionAt γ (f s (y + s • v)) v

/-- Initial weighted moment in (1.5), allowing an infinite spatial supremum integral. -/
def initialSupMoment (γ : ℝ) (g : R3 → R3 → ℝ) : ENNReal :=
  ∫⁻ v : R3, ENNReal.ofReal (V v ^ γ) * ⨆ x : R3, ENNReal.ofReal (g x v)

/-- Weighted moment of the pointwise supremum over all future times and positions. -/
def solutionSupMoment (γ : ℝ) (f : Density) : ENNReal :=
  ∫⁻ v : R3, ENNReal.ofReal (V v ^ γ) *
    ⨆ t : Ici (0 : ℝ), ⨆ x : R3, ENNReal.ofReal (f t x v)

/-- The first singular limit in (1.3). -/
def FrequencyDiverges (γ : ℝ) (f : Density) : Prop :=
  Tendsto (fun t => ∫ w : R3, ‖w‖ ^ γ * f t 0 w) (𝓝[<] 1) atTop

/-- Comparability to the critical logarithmic tail on the focusing line. -/
def ComparableTail (γ b : ℝ) (g : R3 → R3 → ℝ) : Prop :=
  let H := fun v => 1 / (V v ^ tailPower γ * Real.log (Real.exp 1 + V v) ^ b)
  ∃ c C A : ℝ, 0 < c ∧ 0 < C ∧ ∀ v, A ≤ ‖v‖ →
    c * H v ≤ g (-v) v ∧ g (-v) v ≤ C * H v

/-- The full six-dimensional Schwartz class. -/
def RapidDatum (g : R3 → R3 → ℝ) : Prop :=
  ∃ a : SchwartzMap (R3 × R3) ℝ, ∀ z, a z = g z.1 z.2

/-- A smooth global solution solves (1.1) also at time one. -/
def SmoothEvolution (γ : ℝ) (f : Density) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) ∧
  (∀ t ≥ 0, ∀ x v, FiniteCollision γ (f t x) v) ∧
  ∀ T : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ y v, HasDerivWithinAt
    (fun s => f s (y + s • v) v) (collisionAt γ (f t (y + t • v)) v) (Icc 0 T) t

/-- The velocity truncation in (1.6). -/
def gaussianCutoff (γ d R : ℝ) (x v : R3) : ℝ :=
  Real.exp (-(V v ^ 2) / R ^ 2) * initialDatum γ d x v

/-- Remark 3 for one initial datum. A finite moment bounds the frequency at
every time. At a focusing maximum the divergence criterion is exact. -/
def MomentConclusion (γ d : ℝ) (g : R3 → R3 → ℝ) (f : Density) : Prop :=
  GlobalMild γ d g f ∧
  solutionSupMoment γ f ≤ 2 * initialSupMoment γ g ∧
  (initialSupMoment γ g < ⊤ → ∀ t ≥ 0,
    Integrable (fun w : R3 => ‖w‖ ^ γ * f t 0 w) ∧
    (∫ w : R3, ‖w‖ ^ γ * f t 0 w) ≤ 2 * (initialSupMoment γ g).toReal) ∧
  (∀ η M : ℝ, 0 < η → 0 ≤ M → (∀ x v, g x v ≤ M / V v ^ (tailPower γ + η)) →
    ¬ FrequencyDiverges γ f) ∧
  ((∀ x v, g x v ≤ g (-v) v) →
    (FrequencyDiverges γ f ↔ initialSupMoment γ g = ⊤) ∧
    ∀ b : ℝ, ComparableTail γ b g → (FrequencyDiverges γ f ↔ b ≤ 1)) ∧
  (RapidDatum g → SmoothEvolution γ f)

/-- Uniform bounds and growth along the family of Gaussian truncations in
Remark 3. All norms in the mixed-norm conclusion are finite. -/
def CutoffConclusion (γ d C c R₀ : ℝ) (S : (R3 → R3 → ℝ) → Density) : Prop :=
  (∀ R : ℝ, 2 ≤ R → Admissible γ d (gaussianCutoff γ d R) ∧
    RapidDatum (gaussianCutoff γ d R) ∧
    MemSobolev (sobolevOrder γ) (fun z => gaussianCutoff γ d R z.1 z.2) ∧
    phaseNorm (sobolevOrder γ) (fun z => gaussianCutoff γ d R z.1 z.2) ≤ C * d) ∧
  (∀ R : ℝ, R₀ ≤ R → c * d ^ 2 * Real.log R ^ (1 / 10 : ℝ) ≤
    -deriv (fun t => S (gaussianCutoff γ d R) t 0 0) 1) ∧
  ∀ χ : R3 × R3 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ z in 𝓝 (0 : R3 × R3), χ z = 1) → ∀ s : ℝ, mixedThreshold γ < s →
    (∀ R : ℝ, 2 ≤ R → ∀ t ≥ 0, Integrable (spatialNormDensity s
      (fun z => χ z * S (gaussianCutoff γ d R) t z.1 z.2)) (volume.prod volume)) ∧
    ∀ M : ℝ, ∀ᶠ R : ℝ in atTop, ∃ t ∈ Ico (0 : ℝ) 1,
      M < Real.sqrt (∫ p, spatialNormDensity s
        (fun z => χ z * S (gaussianCutoff γ d R) t z.1 z.2) p ∂volume.prod volume)

/-- A single solution operator for the general data and the entire family (1.6).
The original analytic datum is sent to the very solution from Theorem 1. -/
def SchwartzConclusion (γ d C c R₀ : ℝ) (f : Density) : Prop :=
  ∃ S : (R3 → R3 → ℝ) → Density, S (initialDatum γ d) = f ∧
    (∀ g, Admissible γ d g → MomentConclusion γ d g (S g)) ∧
    CutoffConclusion γ d C c R₀ S

/-- **Theorem 1 and Remarks 2–3.** For every hard potential exponent `0 ≤ γ ≤ 1`, including the constant
kernel and hard spheres, the same numerical amplitude threshold `2⁻¹⁶` suffices.

1. The datum (1.2) is strictly positive, real analytic and in `C_b^⌊p/a⌋ ∩ H^sγ`.
2. Its solution is positive, smooth up to the initial time and continuous in `H^sγ`
   before focusing. It satisfies (1.1) along every characteristic, with a right derivative
   at time zero.
3. The same density is a conservative mild solution on every finite time interval. It satisfies the
   pointwise bound and has finite mass, energy, spatial second moment and absolute entropy.
   Nonnegative conservative mild competitors agree almost everywhere before time one.
4. At the origin the collision frequency tends to `+∞` and the time derivative tends to
   `-∞` as in (1.3). The order-`m` derivative in the first spatial coordinate is unbounded
   in every neighbourhood of `(t,x) = (1,0)` at zero velocity, even along the first axis.
5. The same solution has the mixed Sobolev loss (1.4) for every spatial order above
   the stated threshold. This holds locally for every cutoff and globally up to the
   initial order. At the endpoints we also record the hard-sphere and constant-kernel
   examples and the distinction between bounded and divergent density.
6. The solution operator in Remark 3 satisfies (1.5), the exact focusing criterion,
   smooth global evolution for Schwartz data and the estimates (1.6). The local
   mixed norms of the truncated solutions grow without bound as the cutoff increases. -/
theorem finite_time_focusing :
    0 < (1 / 2 ^ 16 : ℝ) ∧
    (∀ γ ε : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < ε → ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ^ 16 ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      phaseNorm (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) < ε ∧
      (∫ z : R3 × R3, ‖z.2‖ ^ 2 * initialDatum γ d z.1 z.2 ∂volume.prod volume) < ε) ∧
    ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ R₀ ∧
    ∀ γ d : ℝ, 0 ≤ γ → γ ≤ 1 → 0 < d → d ≤ 1 / 2 ^ 16 →
    (∀ x v, 0 < initialDatum γ d x v) ∧
    AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
    ContDiff ℝ (⌊tailPower γ / widthPower γ⌋₊ : ℕ)
      (fun z : R3 × R3 => initialDatum γ d z.1 z.2) ∧
    (∀ j : ℕ, j ≤ ⌊tailPower γ / widthPower γ⌋₊ →
      ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (fun p : R3 × R3 => initialDatum γ d p.1 p.2) z‖ ≤ M) ∧
    MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
    ∃ f : Density,
      (∀ x v, f 0 x v = initialDatum γ d x v) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * B γ v) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R3 × R3 => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ) ∧
      ContinuousSobolev (sobolevOrder γ) f ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision γ (f t x) v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => f s (y + s • v) v)
        (collisionAt γ (f t (y + t • v)) v) (Ico 0 1) t) ∧
      (∀ T : ℝ, 0 ≤ T → ConservativeMild γ d T f) ∧
      (∀ t ∈ Ici (0 : ℝ), FiniteMoments f t) ∧
      (∀ g : Density, (∀ T ∈ Ico (0 : ℝ) 1, MildCompetitor γ d T g) →
        (fun p : ℝ × R3 × R3 => f p.1 p.2.1 p.2.2)
          =ᵐ[(volume.restrict (Ico 0 1)).prod (volume.prod volume)]
            (fun p => g p.1 p.2.1 p.2.2)) ∧
      Tendsto (fun t => ∫ w : R3, ‖w‖ ^ γ * f t 0 w) (𝓝[<] 1) atTop ∧
      Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] 1) atBot ∧
      (∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
        ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (derivativeOrder γ) (axisTrace f t) r|) ∧
      (∀ χ : R3 × R3 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ᶠ z in 𝓝 (0 : R3 × R3), χ z = 1) →
        ∀ s : ℝ, mixedThreshold γ < s → MixedLoss f s χ) ∧
      (∀ s : ℝ, mixedThreshold γ < s → s ≤ sobolevOrder γ → MixedLoss f s (fun _ => 1)) ∧
      ((∃ s : ℝ, mixedThreshold γ < s ∧ s ≤ sobolevOrder γ) ↔ 1 / 8 < γ) ∧
      (γ = 1 → MixedLoss f 6 (fun _ => 1)) ∧
      (γ = 0 → ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
        ∃ r r' : ℝ, |r| < δ ∧ |r'| < δ ∧ r < r' ∧
          M < |iteratedDeriv 2 (axisTrace f t) r' - iteratedDeriv 2 (axisTrace f t) r| /
            |r' - r| ^ (3 / 4 : ℝ)) ∧
      (γ = 0 → Tendsto (fun t => ∫ w : R3, f t 0 w) (𝓝[<] 1) atTop) ∧
      (0 < γ → Integrable (B γ) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ x,
        Integrable (f t x) ∧ 0 ≤ (∫ w : R3, f t x w) ∧
        (∫ w : R3, f t x w) ≤ 2 * d * ∫ w : R3, B γ w) ∧
      SchwartzConclusion γ d C c R₀ f := by
  sorry

end BoltzmannBlowupChallenge
