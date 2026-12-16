module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite-time singularities for the Boltzmann equation in the whole space: prescribing a Navier–Stokes blow-up profile

This is Theorem 1 (`th:main`) and Remarks 2–4.
For the same sequence of Knudsen numbers, two families
develop singularities and a third stays smooth through the terminal time.
All three have the same earlier fluid limit. The two singular families
track a prescribed current profile on the shrinking spatial scale.

`Incompressible` defines the equation, the profiles, the continuation and the
global fluid limit using measures and norms on Euclidean space. Only the
application to the viscosity-one trajectory assumes the Alpöge–Buckmaster
estimates. The explicit example with zero limiting velocity is unconditional.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowupChallenge

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- Euclidean position or velocity space, with its Lebesgue measure. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- A density evaluated at time, position and velocity. -/
abbrev Density := ℝ → R3 → R3 → ℝ

/-- The Japanese bracket of a velocity. -/
def V (v : R3) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- An incoming partner velocity and an outgoing relative direction. -/
abbrev Scatter := R3 × Metric.sphere (0 : R3) 1

/-- The measure `dw dσ/(4π)` in the collision integral. -/
def scatteringMeasure : Measure Scatter :=
  (volume : Measure R3).prod
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure R3).toSphere)

namespace Incompressible

/-- A time-dependent spatial vector field. -/
abbrev FluidField := ℝ → R3 → R3
/-- A position and a velocity. -/
abbrev Phase := R3 × R3
/-- Coordinate unit vector. -/
def axis (i : Fin 3) : R3 := EuclideanSpace.single i 1
/-- Parabolic spatial scale ℓ. -/
def ell (T t : ℝ) := Real.sqrt (T-t)
/-- Position after free flight of duration t. -/
def freeX (ε t : ℝ) (x v : R3) : R3 := x + (t / ε) • v
/-- Integrand for the weighted phase norm. -/
def phaseWeight (j : ℝ) (f : R3 → R3 → ℝ) (p : Phase) : ℝ := V p.2 ^ j * |f p.1 p.2|

/-- Real weighted norm used with an integrability condition. -/
def weightedPhaseNorm (j : ℝ) (f : R3 → R3 → ℝ) :=
  ∫ p : R3 × R3, V p.2 ^ j * |f p.1 p.2| ∂volume.prod volume

/-- Unit centred Maxwellian. -/
def M (v : R3) : ℝ := ((2 * Real.pi) ^ (-(3:ℝ)/2)) * Real.exp (-(‖v‖^2) / 2)
/-- Velocity integral of a slice. -/
def mass (f : R3 → ℝ) : ℝ := ∫ v, f v
/-- Local particle density. -/
def rho (F : Density) (t : ℝ) (x : R3) : ℝ := mass (F t x)
/-- Full rescaled current, including its potential part. -/
def current (ε : ℝ) (F : Density) (t : ℝ) (x : R3) : R3 := ε⁻¹ • ∫ v, F t x v • v
/-- Entropy density relative to the centred Maxwellian. -/
def entropyTerm (v : R3) (a : ℝ) : ℝ := a * Real.log (a / M v) - a + M v
/-- Relative entropy on the whole space. -/
def entropy (f : R3 → R3 → ℝ) : ℝ := ∫ z : Phase, entropyTerm z.2 (f z.1 z.2) ∂volume.prod volume

/-- Iterated coordinate derivatives in three dimensions. -/
def xDeriv : List (Fin 3) → (R3 → ℝ) → R3 → ℝ
  | [], f => f
  | i :: l, f => fun x => fderiv ℝ (xDeriv l f) x (axis i)

/-- Coordinate component of a time-dependent vector field. -/
def component (u : FluidField) (i : Fin 3) (t : ℝ) (x : R3) : ℝ := u t x i

/-- Spatially smooth representatives continuous in each Hᵐ, using all partials through order m. -/
structure SobolevSlab (S : ℝ) (f : ℝ → R3 → ℝ) : Prop where
  /-- Smoothness at each time, including both endpoints. -/ smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (f t)
  /-- Each derivative is in L². -/ mem : ∀ l, ∀ t ∈ Icc 0 S, MemLp (xDeriv l (f t)) 2 volume
  /-- Continuity in the L² norm of each derivative. -/
  limit : ∀ l, ∀ t ∈ Icc 0 S,
    Tendsto (fun r => (eLpNorm (xDeriv l (f r) - xDeriv l (f t)) 2 volume).toReal)
      (𝓝[Icc 0 S] t) (𝓝 0)

/-- Classical flow in `eq:NS` with time derivative on (0,T) and initial trace in every Hᵐ. -/
structure ClassicalFlow (ν T : ℝ) (u : FluidField) : Prop where
  /-- All Sobolev orders. -/ velocity : ∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i)
  /-- Compact support of the initial velocity. -/ compact : HasCompactSupport (u 0)
  /-- Incompressibility. -/ div : ∀ t ∈ Ico 0 T, ∀ x, ∑ i : Fin 3, xDeriv [i] (component u i t) x = 0
  /-- Time differentiability. -/
  time : ∀ t ∈ Ioo 0 T, ∀ i x, DifferentiableAt ℝ (fun r => component u i r x) t
  /-- Local continuity of the classical time derivative. -/
  time_cont : ∀ i, ContinuousOn
    (fun z : ℝ × R3 => deriv (fun r => component u i r z.2) z.1) (Ioo 0 T ×ˢ univ)
  /-- The pointwise momentum equation with arbitrary differentiable pressure. -/
  equation : ∃ p : ℝ → R3 → ℝ, ∀ t ∈ Ioo 0 T, Differentiable ℝ (p t) ∧ ∀ x i,
    deriv (fun r => component u i r x) t +
      (∑ j : Fin 3, u t x j * xDeriv [j] (component u i t) x) +
      xDeriv [i] (p t) x =
      ν * ∑ j : Fin 3, xDeriv [j,j] (component u i t) x

/-- A column of the spatial derivative of a vector field. -/
def spatialDerivative (i : Fin 3) (u : R3 → R3) (x : R3) : R3 := fderiv ℝ u x (axis i)
/-- Divergence-free spatial slice. -/
def solenoidal (u : R3 → R3) : Prop := ∀ x, ∑ i : Fin 3, spatialDerivative i u x i = 0

/-- Smooth representative in the space X of the fluid manuscript. -/
def MemX (u : R3 → R3) : Prop :=
  ContDiff ℝ ∞ u ∧ MemLp u 6 volume ∧ ∀ i, MemLp (spatialDerivative i u) 2 volume

/-- Sum of the L² norms of the spatial derivatives. -/
def gradNorm (u : R3 → R3) : ℝ := ∑ i : Fin 3, (eLpNorm (spatialDerivative i u) 2 volume).toReal

/-- The sum norm of the space X in (H). -/
def xNorm (u : R3 → R3) : ℝ :=
  (eLpNorm u 6 volume).toReal + ∑ i : Fin 3, (eLpNorm (spatialDerivative i u) 2 volume).toReal

/-- Rescaling of a single spatial slice by r. -/
def rescale (r : ℝ) (u : R3 → R3) (x : R3) : R3 := r • u (r • x)
/-- The family of time-dependent profiles in (H). -/
def profilePath (T : ℝ) (u : FluidField) (r s : ℝ) : R3 → R3 := rescale r (u (T - r^2*s))
/-- Time window in the profile hypothesis. -/
def profileWindow : Set ℝ := Icc ((1 : ℝ) / 4) 4
/-- Range of scales in (H). -/
def scaleRange (T : ℝ) : Set ℝ := Ioo 0 (Real.sqrt T / 2)

/-- Profile smoothness, decay and rotated periodicity in (1.2)–(1.3) of AB. -/
structure RotatingProfile (W : FluidField) : Prop where
  /-- Spatial smoothness of the similarity profile. -/ smooth : ∀ s, ContDiff ℝ ∞ (W s)
  /-- Joint continuity of the profile. -/ continuous : Continuous (Function.uncurry W)
  /-- Joint continuity of the derivative. -/ gradient : Continuous (fun z : ℝ × R3 => fderiv ℝ (W z.1) z.2)
  /-- The spatial decay bounds of (1.3). -/
  decay : ∃ C > (0 : ℝ), ∀ s x, ‖W s x‖ ≤ C / (1 + ‖x‖) ∧
    ‖fderiv ℝ (W s) x‖ ≤ C / (1 + ‖x‖)^2
  /-- A time shift by the period acts on both argument and value by an isometry. -/
  period : ∃ S > (0 : ℝ), ∃ R : R3 ≃ₗᵢ[ℝ] R3, ∀ s x, W (s+S) x = R (W s (R.symm x))

/-- Formula (1.4) in physical variables at terminal time one. -/
def similarFlow (W : FluidField) (t : ℝ) := rescale (ell 1 t)⁻¹ (W (-Real.log (1-t)))

/-- External viscosity-one flow, blow-up rate and profile error in (1.6) of AB. -/
structure AlpogeBuckmaster (u : FluidField) : Prop where
  /-- Viscosity-one flow with smooth compact initial data. -/ flow : ClassicalFlow 1 1 u
  /-- Existence of the similarity profile and quantitative estimates. -/
  asymptotics : ∃ W : FluidField, RotatingProfile W ∧
    ∃ κ ∈ Ioo (0:ℝ) (1/4), ∃ c > (0:ℝ), ∃ C ≥ c, ∀ t ∈ Ico (0:ℝ) 1,
      c * (1-t) ^ (-(1:ℝ)/4) ≤ gradNorm (u t) ∧
      gradNorm (u t) ≤ C * (1-t) ^ (-(1:ℝ)/4) ∧
      gradNorm (u t - similarFlow W t) ≤ C * (1-t) ^ (κ-1/4)

/-- The viscosity-two trajectory in the manuscript. -/
def twice (u : FluidField) : FluidField := fun t x => (2 : ℝ) • u (2*t) x

/-- Velocities after scattering. Only the diagonal of the bilinear operator is used. -/
def QplusTerm (f g : R3 → ℝ) (v : R3) (p : Scatter) : ℝ :=
  let w := p.1
  let σ := p.2.val
  f ((1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)) *
    g ((1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ))

/-- Gain averaged over the uniform outgoing direction. -/
def Qplus (f g : R3 → ℝ) (v : R3) : ℝ := ∫ p, QplusTerm f g v p ∂scatteringMeasure
/-- Collision operator for the constant kernel (pseudo-Maxwell molecules). For f = g the loss is f(v) times the density. -/
def Q (f g : R3 → ℝ) (v : R3) : ℝ := Qplus f g v - (f v * mass g + g v * mass f) / 2

/-- The spatially homogeneous reference gas on phase space. -/
def equilibrium (_x v : R3) := M v

/-- Finiteness of a weighted phase norm, with a quantitative bound. -/
structure Bound (j : ℝ) (f : R3 → R3 → ℝ) (C : ℝ) : Prop where
  /-- The density is a jointly measurable representative. -/ measurable : Measurable (Function.uncurry f)
  /-- Absolute integrability. -/ integrable : Integrable (phaseWeight j f) (volume.prod volume)
  /-- Bound on the integral. -/ le : weightedPhaseNorm j f ≤ C

/-- Entropy production per pair of velocities and outgoing direction. -/
def pairEntropy (f : R3 → ℝ) (p : R3 × Scatter) :=
  let a := QplusTerm f f p.1 p.2
  let b := f p.1 * f p.2.1
  (a - b) * Real.log (a / b) / 4

/-- Entropy dissipation of a phase density, with the angular probability law. -/
def entropyLoss (f : R3 → R3 → ℝ) :=
  ∫ z : R3 × R3 × Scatter, pairEntropy (f z.1) z.2
    ∂volume.prod (volume.prod scatteringMeasure)

/-- Trace and entropy properties from §5 on the whole closed time interval. -/
structure Trace (ε U : ℝ) (F : Density) : Prop where
  /-- Uniform second moment. -/ bounded : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, Bound 2 (F t - equilibrium) C
  /-- Strong continuity in the weighted phase norm, including the trace. -/
  continuous : ∀ t ∈ Icc 0 U,
    Tendsto (fun s => weightedPhaseNorm 2 (F s - F t)) (𝓝[Icc 0 U] t) (𝓝 0)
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
  /-- Continuous entropy. -/ entropy_continuous : ContinuousOn (fun t => entropy (F t)) (Icc 0 U)
  /-- Finiteness of the nonnegative dissipation integrand for almost every time. -/
  production_integrable : ∀ᵐ t ∂volume.restrict (Icc 0 U),
    Integrable (fun z : R3 × R3 × Scatter => pairEntropy (F t z.1) z.2)
      (volume.prod (volume.prod scatteringMeasure))
  /-- Finite dissipation. -/ dissipation_integrable : IntegrableOn (fun t => entropyLoss (F t)) (Icc 0 U)
  /-- Entropy identity on every closed subinterval starting at zero. -/
  identity : ∀ t ∈ Icc 0 U, entropy (F t) +
    (ε ^ 2)⁻¹ * (∫ s in Icc 0 t, entropyLoss (F s)) = entropy (F 0)

/-- Weighted first-order preparation error in part (i) of the theorem. -/
def initialError (ε : ℝ) (U : FluidField) (F : Density) (x v : R3) : ℝ :=
  ε⁻¹ * (F 0 x v - M v) - M v * ⟪v, U 0 x⟫

/-- Smooth data with three bounded derivatives and local rapid velocity decay of every jet. -/
structure Initial (F : Density) : Prop where
  /-- Strict positivity everywhere. -/ positive : ∀ x v, 0 < F 0 x v
  /-- Smoothness in both phase variables. -/ smooth : ContDiff ℝ ∞ (Function.uncurry (F 0))
  /-- Uniform bounds through order three. -/
  bounded : ∀ m : ℕ, m ≤ 3 → ∃ C : ℝ, ∀ z,
    ‖iteratedFDeriv ℝ m (Function.uncurry (F 0)) z‖ ≤ C
  /-- Local Schwartz estimates in velocity. -/
  rapid : ∀ m k : ℕ, ∀ R : ℝ, ∃ C : ℝ, ∀ x v : R3, ‖x‖ ≤ R →
    V v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (F 0)) (x,v)‖ ≤ C

/-- Pointwise solution of the scaled equation before time T. -/
structure ClassicalSolution (ε T : ℝ) (F : Density) : Prop where
  /-- Global pointwise upper bound on the slab. -/ bounded : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x v, F t x v ≤ C
  /-- Strict positivity. -/ positive : ∀ t ∈ Ico 0 T, ∀ x v, 0 < F t x v
  /-- Continuous differentiability up to the initial time. -/
  joint : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ)
  /-- Smooth spatial and velocity slices. -/ smooth : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- Pointwise existence of the two collision terms and the velocity moment. -/
  collision : ∀ t ∈ Ico 0 T, ∀ x,
    Integrable (F t x) ∧ Integrable (fun v => F t x v • v) ∧
      ∀ v, Integrable (QplusTerm (F t x) (F t x) v) scatteringMeasure
  /-- The material derivative in the scaled Boltzmann equation. -/
  equation : ∀ t ∈ Ico 0 T, ∀ y v,
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      ((ε^2)⁻¹ * Q (F t (freeX ε t y v)) (F t (freeX ε t y v)) v) (Ico 0 T) t

/-- Smooth solution up to a time strictly greater than the prescribed focus. -/
def SmoothThrough (ε T : ℝ) (F : Density) : Prop :=
  ∃ U > T, ClassicalSolution ε U F ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 U ×ˢ univ)

/-- Local continuation across the singular time, with a density bound integrable in time. -/
def Continued (ε T : ℝ) (F : Density) : Prop :=
  ∃ U > T, Trace ε U F ∧
    (∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v) ∧
    ∃ k : ℝ → ℝ, IntegrableOn k (Icc 0 U) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ x, Integrable (F t x) ∧ rho F t x ≤ k t

/-- Preparation and convergence in (i)–(ii), common to all three families. -/
structure PreparedFamily (ε : ℕ → ℝ) (T : ℝ) (u : FluidField) (F : ℕ → Density) : Prop where
  /-- Initial data for each Knudsen number. -/ initial : ∀ n, Initial (F n)
  /-- Exact positive classical equations before T. -/ solution : ∀ n, ClassicalSolution (ε n) T (F n)
  /-- Strong trace and entropy identity through T. -/ trace : ∀ n, Trace (ε n) T (F n)
  /-- Finiteness of the reference energy. -/ energy : Integrable (fun x => ‖u 0 x‖^2)
  /-- Energy-matched relative entropy. -/
  entropy_limit : Tendsto (fun n => ((ε n)^2)⁻¹ * entropy (F n 0))
    atTop (𝓝 ((∫ x, ‖u 0 x‖^2) / 2))
  /-- Integrability of the scaled initial discrepancy with two velocity moments. -/
  integrable : ∀ n, Integrable (phaseWeight 2 (initialError (ε n) u (F n)))
    (volume.prod volume)
  /-- Weighted L¹ preparation. -/
  preparation : Tendsto (fun n => weightedPhaseNorm 2 (initialError (ε n) u (F n)))
    atTop (𝓝 0)
  /-- Uniform convergence on the entire space before any earlier time. -/
  convergence : ∀ S < T, ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S, ∀ x,
    |rho (F n) t x - 1| ≤ η ∧ ‖current (ε n) (F n) t x - u t x‖ ≤ η

/-- Part (iii), at an individual Knudsen number. -/
structure Matches (ε T : ℝ) (u : FluidField) (F : Density) : Prop where
  /-- Finite norms for the actual unprojected current. -/ mem : ∀ t ∈ Ico 0 T, MemX (current ε F t)
  /-- Convergence to the prescribed profile in X after rescaling. -/
  limit : Tendsto (fun t => xNorm (rescale (ell T t) (current ε F t - u t))) (𝓝[<] T) (𝓝 0)
  /-- The two-sided power law in the original variables. -/
  rate : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t) ^ (-(1:ℝ)/4) ≤ gradNorm (current ε F t) ∧
      gradNorm (current ε F t) ≤ C * (T-t) ^ (-(1:ℝ)/4)

/-- The velocity obtained by dividing the full current by density. -/
def bulk (ε : ℝ) (F : Density) (t : ℝ) (x : R3) : R3 := (rho F t x)⁻¹ • current ε F t x

/-- Convergence in H¹ on each ball, measured by the field and its three spatial derivatives. -/
def LocalH1 (T : ℝ) (w : FluidField) : Prop :=
  ∀ R > (0:ℝ), let μ := volume.restrict (Metric.ball (0:R3) R)
    (∀ t ∈ Ico 0 T, ContDiff ℝ 1 (w t) ∧ MemLp (w t) 2 μ ∧
      ∀ i, MemLp (spatialDerivative i (w t)) 2 μ) ∧
    Tendsto (fun t => (eLpNorm (w t) 2 μ).toReal) (𝓝[<] T) (𝓝 0) ∧
    ∀ i, Tendsto (fun t => (eLpNorm (spatialDerivative i (w t)) 2 μ).toReal)
      (𝓝[<] T) (𝓝 0)

/-- Spatial breakdown in every neighbourhood, detected along the first coordinate axis. -/
def AxisUnbounded (m : ℕ) (T : ℝ) (F : Density) : Prop :=
  ∀ η > (0:ℝ), ∀ M : ℝ, ∃ t ∈ Ioo (T-η) T, 0 < t ∧
    ∃ r : ℝ, |r| < η ∧ M < |iteratedDeriv m (fun s => F t (s • axis 0) 0) r|

/-- Remark 3 at every small dyadic radius, at one of the two endpoints in (6.3). -/
def SecondDerivativeRate (T : ℝ) (F : Density) : Prop :=
  ∀ᶠ n : ℕ in atTop, let r := ((2:ℝ)^n)⁻¹
    let s := r^((371:ℝ)/192)
    ∃ t ∈ Ioo 0 T, (T-t = s ∨ T-t = s/2) ∧ ∃ x : ℝ, |x| ≤ r ∧
      r^(-(23:ℝ)/384) ≤ |iteratedDeriv 2 (fun y => F t (y • axis 0) 0) x|

/-- The bounded-density option of (iv), including the extra derivative estimate of Remark 3. -/
structure BoundedDensity (ε T : ℝ) (u : FluidField) (F : Density) : Prop where
  /-- Uniform bound on the density up to T. -/ bound : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ C
  /-- Local uniform convergence of the rescaled density. -/
  limit : ∀ R > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x : R3, ‖x‖ ≤ R →
    |rho F t (ell T t • x) - 1| ≤ η
  /-- Local H¹ convergence. -/ quotient : LocalH1 T (fun t => rescale (ell T t) (bulk ε F t - u t))
  /-- Unbounded third derivative. -/ third : AxisUnbounded 3 T F
  /-- Dyadic curvature bound. -/ second : SecondDerivativeRate T F
  /-- The density at the focus is finite and has been normalised to one. -/
  focus : (∀ t ∈ Icc 0 T, ∀ x, Integrable (F t x)) ∧
    ContinuousOn (Function.uncurry (rho F)) (Icc 0 T ×ˢ univ) ∧ rho F T 0 = 1

/-- The concentrating-density option of (iv). -/
def Concentrates (T : ℝ) (F : Density) : Prop :=
  Tendsto (fun t => rho F t 0) (𝓝[<] T) atTop ∧
    Tendsto (fun t => deriv (fun s => F s 0 0) t) (𝓝[<] T) atBot

/-- Coordinates in three spatial dimensions. -/
abbrev Idx := Fin 3
/-- The three columns of a gradient. -/
abbrev Columns := Idx → R3 → R3
/-- The gradient of a time-dependent vector field. -/
abbrev Gradient := ℝ → Columns
/-- Representatives of a vector field and its three gradient columns. -/
abbrev SpatialData := (R3 → R3) × Columns
/-- Record a time slice with its prescribed weak gradient. -/
def atTime (w : FluidField) (dw : Gradient) (t : ℝ) : SpatialData := (w t, dw t)
/-- Record a spatial field with its classical derivative. -/
def classical (v : R3 → R3) : SpatialData := (v, fun i => spatialDerivative i v)
/-- The formula for the action of spatial rescaling on values and gradients. -/
def scale (r : ℝ) (A : SpatialData) : SpatialData := (rescale r A.1, fun i x => r^2 • A.2 i (r • x))

/-- The rescaled path of the value and weak gradient. -/
def pathX (T : ℝ) (w : FluidField) (dw : Gradient) (r s : ℝ) : SpatialData :=
  scale r (atTime w dw (T - r^2*s))

/-- The sum norm on the gradient columns. -/
def columnNorm (A : SpatialData) : ℝ := ∑ i, (eLpNorm (A.2 i) 2 volume).toReal
/-- The sum norm in X, always used with separate finiteness conditions. -/
def sizeX (A : SpatialData) : ℝ := (eLpNorm A.1 6 volume).toReal + columnNorm A

/-- Finiteness in the product of L⁶ and three copies of L². -/
structure FiniteX (A : SpatialData) : Prop where
  /-- Integrability of the values. -/ value : MemLp A.1 6 volume
  /-- Integrability of each column. -/ column : ∀ i, MemLp (A.2 i) 2 volume

/-- The columns are weak spatial derivatives of the field. -/
def WeakColumns (A : SpatialData) : Prop :=
  ∀ i : Idx, ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => φ x • A.2 i x) ∧
    Integrable (fun x => fderiv ℝ φ x (axis i) • A.1 x) ∧
    (∫ x, φ x • A.2 i x) = -(∫ x, fderiv ℝ φ x (axis i) • A.1 x)

/-- Solenoidality of a weak gradient is its almost everywhere zero trace. -/
def DivFree (A : SpatialData) : Prop := ∀ᵐ x ∂volume, ∑ i : Idx, A.2 i x i = 0

/-- Rescaled error between a classical field and a target with a weak gradient. -/
def rescaledError (T : ℝ) (v w : FluidField) (dw : Gradient) (t : ℝ) : SpatialData :=
  classical (rescale (ell T t) (v t)) - scale (ell T t) (atTime w dw t)

/-- Convergence in H¹ on each ball using weak partial derivatives. -/
def LocalWeak (T : ℝ) (A : ℝ → SpatialData) : Prop :=
  (∀ t ∈ Ico 0 T, WeakColumns (A t)) ∧
  ∀ R > (0:ℝ), let μ := volume.restrict (Metric.ball (0:R3) R)
    (∀ t ∈ Ico 0 T, MemLp (A t).1 2 μ ∧ ∀ i, MemLp ((A t).2 i) 2 μ) ∧
    Tendsto (fun t => (eLpNorm (A t).1 2 μ).toReal) (𝓝[<] T) (𝓝 0) ∧
    ∀ i, Tendsto (fun t => (eLpNorm ((A t).2 i) 2 μ).toReal) (𝓝[<] T) (𝓝 0)

/-- Part (iii) with a weakly differentiable target. -/
structure RoughMatches (ε T : ℝ) (w : FluidField) (dw : Gradient) (F : Density) : Prop where
  /-- Regular current in X. -/ mem : ∀ t ∈ Ico 0 T, MemX (current ε F t)
  /-- Membership of the rescaled error in X, including weak differentiation. -/
  regular : ∀ t ∈ Ico 0 T, FiniteX (rescaledError T (current ε F) w dw t) ∧
    WeakColumns (rescaledError T (current ε F) w dw t)
  /-- The rescaled error tends to zero in X. -/
  limit : Tendsto (fun t => sizeX (rescaledError T (current ε F) w dw t)) (𝓝[<] T) (𝓝 0)
  /-- Two-sided rate for the current gradient. -/
  rate : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t) ^ (-(1:ℝ)/4) ≤ gradNorm (current ε F t) ∧
      gradNorm (current ε F t) ≤ C * (T-t) ^ (-(1:ℝ)/4)

/-- Bounded-density alternative with a weakly differentiable target. -/
structure RoughBoundedDensity (ε T : ℝ) (w : FluidField) (dw : Gradient) (F : Density) : Prop where
  /-- Uniform density bound. -/ bound : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ C
  /-- Local uniform convergence of the density. -/
  limit : ∀ R > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x : R3, ‖x‖ ≤ R →
    |rho F t (ell T t • x) - 1| ≤ η
  /-- Intrinsic velocity convergence in local H¹. -/ quotient : LocalWeak T (rescaledError T (bulk ε F) w dw)
  /-- Third derivative singularity. -/ third : AxisUnbounded 3 T F
  /-- Quantitative second derivative singularity. -/ second : SecondDerivativeRate T F
  /-- The density at the focus is finite and has been normalised to one. -/
  focus : (∀ t ∈ Icc 0 T, ∀ x, Integrable (F t x)) ∧
    ContinuousOn (Function.uncurry (rho F)) (Icc 0 T ×ˢ univ) ∧ rho F T 0 = 1

/-- The spatial derivative columns of a time-dependent classical field. -/
def derivative (w : FluidField) : Gradient := fun t i => spatialDerivative i (w t)
/-- A velocity gradient with the Euclidean tensor norm. -/
abbrev Tensor := PiLp 2 (fun _ : Idx => R3)
/-- Assemble the gradient columns into a tensor-valued function. -/
def tensor (D : Columns) (x : R3) : Tensor := WithLp.toLp 2 fun i => D i x
/-- The homogeneous H¹ seminorm with the Euclidean tensor convention. -/
def homogeneous (D : Columns) : ℝ := (eLpNorm (tensor D) 2 volume).toReal

/-- The sum of the velocity L⁶ norm and the L² norm of its Euclidean gradient matrix. -/
abbrev Ambient :=
  WithLp 1 (Lp R3 6 (volume : Measure R3) ×
    PiLp 2 (fun _ : Idx => Lp R3 2 (volume : Measure R3)))

/-- The weak derivative graph, representing the space X in (H). -/
abbrev X := {z : Ambient // WeakColumns (z.fst,fun i => z.snd i)}

/-- Hypothesis (H) with compactness in the uniform topology and the full gradient norm. -/
def Hypothesis (T : ℝ) (w : FluidField) (dw : Gradient) : Prop :=
  letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
  (∃ f : ↥(scaleRange T) → C(↥profileWindow,X),
    (∀ r s, (f r s).val.fst =ᵐ[volume] profilePath T w r.val s.val) ∧
      IsCompact (closure (range f))) ∧
    0 < liminf (fun t => Real.sqrt (ell T t) * homogeneous (dw t)) (𝓝[<] T)

/-- A smooth, solenoidal target satisfying (H). -/
def Profile (T : ℝ) (w : FluidField) : Prop :=
  (∀ t ∈ Ico 0 T, MemX (w t)) ∧ (∀ t ∈ Ico 0 T, solenoidal (w t)) ∧
    Hypothesis T w (derivative w)

/-- The target may instead have only a weak gradient. -/
def RoughProfile (T : ℝ) (w : FluidField) (dw : Gradient) : Prop :=
  (∀ t ∈ Ico 0 T, FiniteX (atTime w dw t)) ∧
    (∀ t ∈ Ico 0 T, WeakColumns (atTime w dw t)) ∧
    (∀ t ∈ Ico 0 T, DivFree (atTime w dw t)) ∧ Hypothesis T w dw

/-- First velocity moment taken after the spatial supremum. -/
def peakMoment (f : R3 → R3 → ℝ) : ENNReal := ∫⁻ v, ⨆ x, ENNReal.ofReal (V v * |f x v|)
/-- The observation on the initial data in §1, with the global Maxwellian removed. -/
def Heavy (F : Density) : Prop := peakMoment (fun x v => F 0 x v - M v) = ⊤
/-- Measurability of the full spacetime representative. -/
def Joint (F : Density) : Prop := Measurable (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2)
/-- Extend from a closed time interval by the two endpoint values. -/
def extend (U : ℝ) (F : Density) : Density := fun t => F (max 0 (min U t))
/-- Signed kinetic source in the equation along free flights. -/
def signed (ε : ℝ) (F : Density) : Density := fun t x v =>
  (ε ^ 2)⁻¹ * Q (F t x) (F t x) v

/-- An integrable majorant of the spatial essential supremum of density at almost every time. -/
def DensityBound (U : ℝ) (F : Density) (a : ℝ → ℝ) : Prop :=
  IntegrableOn a (Icc 0 U) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x ∂volume, rho F t x ≤ a t

/-- Nonnegativity in spacetime, up to null sets. -/
def Nonnegative (U : ℝ) (F : Density) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x ∂volume, ∀ᵐ v ∂volume, 0 ≤ F t x v

/-- Mild uniqueness class. Clamping time to the slab leaves values outside it unrestricted. -/
structure MildData (ε U : ℝ) (F : Density) : Prop where
  /-- Joint measurability up to the endpoints. -/ measurable : Joint (extend U F)
  /-- Nonnegativity for almost every time, position and velocity. -/ nonnegative : Nonnegative U F
  /-- Integrable density majorant. -/ density : ∃ a, DensityBound U F a
  /-- The spatially homogeneous part must be subtracted before using L¹. -/
  fluctuation : ∀ t ∈ Icc 0 U, Integrable (Function.uncurry (F t - equilibrium))
    (volume.prod volume)
  /-- Continuity of the fluctuation in the phase L¹ norm. -/
  continuous : ∀ t ∈ Icc 0 U,
    Tendsto (fun s => weightedPhaseNorm 0 (F s - F t)) (𝓝[Icc 0 U] t) (𝓝 0)
  /-- Existence of the integrals in the characteristic formula. -/
  flight : ∀ᵐ z : Phase ∂volume.prod volume, IntegrableOn
    (fun s => signed ε F s (freeX ε s z.1 z.2) z.2) (Icc 0 U)
  /-- The initial value plus the signed source integral, for each time. -/
  mild : ∀ t ∈ Icc 0 U, ∀ᵐ z : Phase ∂volume.prod volume,
    F t (freeX ε t z.1 z.2) z.2 = F 0 z.1 z.2 +
      ∫ s in Icc 0 t, signed ε F s (freeX ε s z.1 z.2) z.2

/-- Equality in phase space up to null sets. -/
def Same (f g : R3 → R3 → ℝ) : Prop := Function.uncurry f =ᵐ[volume.prod volume] Function.uncurry g

/-- A C¹ normaliser on the nonnegative half-line with a right derivative at zero. -/
structure Normalizer (Γ γ : ℝ → ℝ) : Prop where
  /-- Right derivative at zero. -/ derivative : ∀ z ∈ Ici 0, HasDerivWithinAt Γ (γ z) (Ici 0) z
  /-- Continuity of the derivative on the full half-line. -/ continuous : ContinuousOn γ (Ici 0)
  /-- GSR Definition 2.1. -/ bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ici 0, |γ z| ≤ C / Real.sqrt (1 + z)

/-- A compactly supported C¹ test in time and either space or phase space. -/
def Test {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (φ : ℝ × X → ℝ) :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ

/-- Product measure on a closed time interval and all phase space. -/
abbrev slab (S U : ℝ) : Measure (ℝ × Phase) := (volume.restrict (Icc S U)).prod (volume.prod volume)

/-- Weak balance with integrable endpoint terms and an absolutely integrable derivative. -/
structure Balance (S U : ℝ) (R W : ℝ → Phase → ℝ) : Prop where
  /-- Integrable boundary terms. -/ boundary : ∀ t ∈ Icc S U, Integrable (R t) (volume.prod volume)
  /-- Absolute integrability of the right-hand side. -/ rate : Integrable (Function.uncurry W) (slab S U)
  /-- Identity between arbitrary times on the slab. -/
  identity : ∀ a ∈ Icc S U, ∀ b ∈ Icc S U, a ≤ b →
    (∫ z, R b z ∂volume.prod volume) - (∫ z, R a z ∂volume.prod volume) =
      ∫ t in Icc a b, ∫ z, W t z ∂volume.prod volume

/-- Normalised gas density M Γ(F/M). -/
def normalized (Γ : ℝ → ℝ) (F : Density) (t : ℝ) (z : Phase) := M z.2 * Γ (F t z.1 z.2 / M z.2)

/-- The renormalised collision term in (2.4) of GSR, before division by ε². -/
def source (γ : ℝ → ℝ) (F : Density) (t : ℝ) (z : Phase) :=
  γ (F t z.1 z.2 / M z.2) * Q (F t z.1) (F t z.1) z.2

/-- Transport derivative of a phase-space test. -/
def transport (ε : ℝ) (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) := fderiv ℝ φ (t,z) (1,ε⁻¹ • z.2,0)

/-- The weak equation for the normalised gas on all subintervals. -/
def Kinetic (ε S U : ℝ) (Γ γ : ℝ → ℝ) (F : Density) (φ : ℝ × Phase → ℝ) :=
  Balance S U
    (fun t z => normalized Γ F t z * φ (t,z))
    (fun t z => normalized Γ F t z * transport ε φ t z +
      (ε^2)⁻¹ * source γ F t z * φ (t,z))

/-- Transport derivative of a spatial test. -/
def drift (ε : ℝ) (ψ : ℝ × R3 → ℝ) (t : ℝ) (z : Phase) := fderiv ℝ ψ (t,z.1) (1,ε⁻¹ • z.2)

/-- Local mass balance with simultaneous integration in position and velocity. -/
def Mass (ε S U : ℝ) (F : Density) (ψ : ℝ × R3 → ℝ) :=
  Balance S U (fun t z => F t z.1 z.2 * ψ (t,z.1))
    (fun t z => F t z.1 z.2 * drift ε ψ t z)

/-- Local integrability and norm continuity in phase space. -/
structure Local (S U : ℝ) (F : Density) : Prop where
  /-- Every time slice is locally integrable. -/
  integrable : ∀ t ∈ Icc S U, ∀ K : Set Phase, IsCompact K →
    IntegrableOn (Function.uncurry (F t)) K (volume.prod volume)
  /-- Local phase L¹ continuity, including at both endpoints. -/
  continuous : ∀ t ∈ Icc S U, ∀ K : Set Phase, IsCompact K →
    Tendsto (fun s => ∫ z in K, |F s z.1 z.2 - F t z.1 z.2| ∂volume.prod volume)
      (𝓝[Icc S U] t) (𝓝 0)

/-- Incoming and outgoing products vanish together, excluding infinite entropy production. -/
def FinitePair (f : R3 → ℝ) (p : R3 × Scatter) : Prop := QplusTerm f f p.1 p.2 = 0 ↔ f p.1 * f p.2.1 = 0

/-- Finite entropy and production with the entropy inequality from the left endpoint. -/
structure Entropy (ε S U : ℝ) (F : Density) : Prop where
  /-- Finite relative entropy at every time. -/
  finite : ∀ t ∈ Icc S U,
    Integrable (fun z : Phase => entropyTerm z.2 (F t z.1 z.2)) (volume.prod volume)
  /-- No infinite values of the logarithmic production on a set of positive measure. -/
  pairs : ∀ᵐ t ∂volume.restrict (Icc S U),
    ∀ᵐ z ∂volume.prod (volume.prod scatteringMeasure), FinitePair (F t z.1) z.2
  /-- Finite spatially integrated dissipation for almost every time. -/
  production : ∀ᵐ t ∂volume.restrict (Icc S U),
    Integrable (fun z : R3 × R3 × Scatter => pairEntropy (F t z.1) z.2)
      (volume.prod (volume.prod scatteringMeasure))
  /-- Total dissipation. -/ dissipation : IntegrableOn (fun t => entropyLoss (F t)) (Icc S U)
  /-- The inequality in GSR (2.10). -/
  inequality : ∀ t ∈ Icc S U, entropy (F t) +
    (ε^2)⁻¹ * (∫ s in Icc S t, entropyLoss (F s)) ≤ entropy (F S)

/-- Renormalised solution on a closed slab, including both extra conclusions of GSR Theorem 2.2. -/
structure Renormalized (ε S U : ℝ) (F : Density) : Prop where
  /-- Positive Knudsen number. -/ knudsen : 0 < ε
  /-- The slab is nonempty. -/ ordered : S ≤ U
  /-- Joint measurability on the slab, stated using a measurable extension. -/
  joint : ∃ G : Density, Measurable (fun z : ℝ × Phase => G z.1 z.2.1 z.2.2) ∧
    ∀ t ∈ Icc S U, G t = F t
  /-- Nonnegative slices. -/ nonnegative : ∀ t ∈ Icc S U, ∀ᵐ z ∂volume.prod volume, 0 ≤ F t z.1 z.2
  /-- Local phase norm continuity. -/ phase : Local S U F
  /-- Finiteness of both gain and loss at almost every phase point. -/
  collision : ∀ t ∈ Icc S U, ∀ᵐ x, Integrable (F t x) ∧
    ∀ᵐ v, Integrable (QplusTerm (F t x) (F t x) v) scatteringMeasure
  /-- Local integrability of the renormalised source for every normaliser. -/
  source_integrable : ∀ Γ γ, Normalizer Γ γ → ∀ K : Set Phase, IsCompact K →
    Integrable (Function.uncurry (source γ F))
      ((volume.restrict (Icc S U)).prod ((volume.prod volume).restrict K))
  /-- The normalised kinetic equation with endpoint terms. -/
  kinetic : ∀ Γ γ, Normalizer Γ γ → ∀ φ, Test φ →
    Kinetic ε S U Γ γ F φ
  /-- Local mass conservation. -/ mass : ∀ ψ, Test ψ → Mass ε S U F ψ
  /-- Entropy bound, including the time integral of production. -/ entropy_law : Entropy ε S U F

/-- Space-time matrix indexed first by spatial derivative, then by velocity component. -/
abbrev MatrixField := Fin 3 → Fin 3 → ℝ × R3 → ℝ
/-- Lebesgue measure from time zero to U, with all spatial positions. -/
abbrev timeSpace (U : ℝ) := (volume.restrict (Icc 0 U)).prod (volume : Measure R3)
/-- A space-time test differentiated in a spatial coordinate. -/
def spaceD (i : Fin 3) (φ : ℝ × R3 → ℝ) (z : ℝ × R3) := fderiv ℝ (fun x => φ (z.1,x)) z.2 (axis i)

/-- Viscosity-two Leray flow with a strong initial trace and energy inequality from time zero. -/
structure Leray (T : ℝ) (u v : FluidField) (A : MatrixField) : Prop where
  /-- Agreement before T. -/ agreement : ∀ t ∈ Ico 0 T, v t = u t
  /-- Strong continuity at the initial time in spatial L². -/
  initial : Tendsto (fun t => (eLpNorm (v t - u 0) 2 volume).toReal) (𝓝[≥] 0) (𝓝 0)
  /-- Weak continuity against every spatial L² field. -/
  continuous : ∀ φ : R3 → R3, MemLp φ 2 volume →
    ContinuousOn (fun t => ∫ x, ⟪v t x, φ x⟫) (Ici 0)
  /-- Joint measurability of the representative. -/ measurable : Measurable (Function.uncurry v)
  /-- Space-time L² control of the velocity. -/ velocity : ∀ U ≥ 0, MemLp (Function.uncurry v) 2 (timeSpace U)
  /-- The matrix represents a square-integrable weak spatial gradient. -/
  gradient : ∀ i j, Measurable (A i j) ∧
    MemLp (A i j) 2 ((volume.restrict (Ici (0:ℝ))).prod volume) ∧
    ∀ U ≥ 0, ∀ φ : ℝ × R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, A i j z * φ z ∂timeSpace U) =
        -(∫ z, v z.1 z.2 j * spaceD i φ z ∂timeSpace U)
  /-- Incompressibility in the sense of distributions. -/
  incompressible : ∀ U ≥ 0, ∀ φ : ℝ × R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∑ i : Fin 3, ∫ z, v z.1 z.2 i * spaceD i φ z ∂timeSpace U) = 0
  /-- Momentum balance for all time-dependent divergence-free tests. -/
  momentum : ∀ U ≥ 0, ∀ W : Fin 3 → ℝ × R3 → ℝ, (∀ j, ContDiff ℝ ∞ (W j)) →
    (∀ j, HasCompactSupport (W j)) → (∀ z, (∑ i, spaceD i (W i) z) = 0) →
    (∑ j, ∫ x, v U x j * W j (U,x)) - (∑ j, ∫ x, u 0 x j * W j (0,x)) =
      (∑ j, ∫ z, v z.1 z.2 j * fderiv ℝ (W j) z (1,0) ∂timeSpace U) +
        ∑ j, ∑ i, ∫ z, (v z.1 z.2 j * v z.1 z.2 i - 2 * A i j z) *
          spaceD i (W j) z ∂timeSpace U
  /-- The viscosity-two energy inequality holds at every time. -/
  energy : ∀ t ≥ 0, MemLp (v t) 2 volume ∧
    (1/2:ℝ) * (∫ x, ‖v t x‖^2) + 2 * (∫ z, ∑ i, ∑ j, A i j z ^ 2 ∂timeSpace t) ≤
      (1/2:ℝ) * (∫ x, ‖u 0 x‖^2)

/-- A compact cylinder for measuring local convergence. -/
abbrev box (U R : ℝ) := (volume.restrict (Icc 0 U)).prod
  (volume.restrict (Metric.closedBall (0 : R3) R))

/-- Strong convergence of the physical currents in local L¹, also after T. -/
def CurrentLimit (e : ℕ → ℝ) (G : ℕ → Density) (v : FluidField) : Prop :=
  ∀ U > (0:ℝ), ∀ R > (0:ℝ),
    (∀ n, Integrable (Function.uncurry (current (e n) (G n))) (box U R)) ∧
    Integrable (Function.uncurry v) (box U R) ∧
    Tendsto (fun n => ∫ z, ‖current (e n) (G n) z.1 z.2 - v z.1 z.2‖ ∂box U R)
      atTop (𝓝 0)

/-- Prepared family continued beyond T with a common subsequence for its global Leray limit. -/
def Family (e : ℕ → ℝ) (T : ℝ) (u : FluidField) (σ : ℕ → ℕ) (F : ℕ → Density) : Prop :=
  PreparedFamily e T u F ∧ Tendsto (fun n => entropy (F n 0)) atTop (𝓝 0) ∧
    ∃ (G : ℕ → Density) (v : FluidField) (A : MatrixField),
      (∀ n, ∀ U ≥ 0, Renormalized (e n) 0 U (G n)) ∧
      (∀ n, ∃ U > T, ∀ t ∈ Icc 0 U, G n t = F n t) ∧
      Leray T u v A ∧ CurrentLimit (e ∘ σ) (G ∘ σ) v

/-- Initial and terminal moments, using extended integrals to record divergence at the focus. -/
def SingularTrace (T : ℝ) (b : Bool) (F : Density) : Prop :=
  Heavy F ∧ 0 < entropy (F 0) ∧
    (∫⁻ v, ENNReal.ofReal (‖v‖ * F T 0 v)) = ⊤ ∧
    (b = false → (∫⁻ v, ENNReal.ofReal (F T 0 v)) = ⊤) ∧
    ∀ t ∈ Icc 0 T, ∀ x,
      (Integrable (F t x) ↔ (t ≠ T ∨ x ≠ 0) ∨ b = true) ∧
      (Integrable (fun v => F t x v • v) ↔ t ≠ T ∨ x ≠ 0)

/-- Both alternatives and the smooth family share one Knudsen sequence and one subsequence. -/
def Prescribed (T : ℝ) (u : FluidField) (alternative : ℝ → Bool → Density → Prop) : Prop :=
  ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ StrictAnti e ∧ Tendsto e atTop (𝓝 0) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ b : Bool, ∃ F : ℕ → Density, Family e T u σ F ∧
        ∀ n, SingularTrace T b (F n) ∧ Continued (e n) T (F n) ∧
          alternative (e n) b (F n)) ∧
      ∃ F : ℕ → Density, Family e T u σ F ∧ ∀ n, SmoothThrough (e n) T (F n)

/-- Theorem 1 and Remark 2, with fluid velocity u and target w. -/
def Prescription (T : ℝ) (u w : FluidField) : Prop :=
  Prescribed T u fun ε b F =>
    Matches ε T w F ∧ if b then BoundedDensity ε T w F else Concentrates T F

/-- The prescription also applies to a target with only weak derivatives. -/
def WeakPrescription (T : ℝ) (u w : FluidField) (dw : Gradient) : Prop :=
  Prescribed T u fun ε b F =>
    RoughMatches ε T w dw F ∧ if b then RoughBoundedDensity ε T w dw F else Concentrates T F

end Incompressible

/-- Theorem 1 and Remarks 2–4. The prescribed current profile may agree with
the viscosity-two limiting flow or be chosen independently. The nonzero
example has no external premise. Only the viscosity-one application
uses the Alpöge–Buckmaster input. -/
theorem finite_time_singularities :
    (∀ T > (0:ℝ), ∀ u, Incompressible.ClassicalFlow 2 T u →
      Incompressible.Hypothesis T u (Incompressible.derivative u) →
        Incompressible.Prescription T u u) ∧
    (∀ T > (0:ℝ), ∀ u, Incompressible.ClassicalFlow 2 T u →
      ∀ w, Incompressible.Profile T w → Incompressible.Prescription T u w) ∧
    (∀ T > (0:ℝ), ∀ u, Incompressible.ClassicalFlow 2 T u →
      ∀ w dw, Incompressible.RoughProfile T w dw → Incompressible.WeakPrescription T u w dw) ∧
    (∀ T > (0:ℝ), ∃ Φ : R3 → R3, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      Incompressible.solenoidal Φ ∧ Φ ≠ 0 ∧
      Incompressible.Prescription T 0 (fun t => Incompressible.rescale
        (Incompressible.ell T t)⁻¹ Φ)) ∧
    (∀ u, Incompressible.AlpogeBuckmaster u →
      Incompressible.Prescription (1/2) (Incompressible.twice u) (Incompressible.twice u)) ∧
    (∀ ε > (0:ℝ), ∀ U ≥ (0:ℝ), ∀ F G, Incompressible.MildData ε U F →
      Incompressible.MildData ε U G → Incompressible.Same (F 0) (G 0) →
        ∀ t ∈ Icc 0 U, Incompressible.Same (F t) (G t)) := by
  sorry

end BoltzmannBlowupChallenge
