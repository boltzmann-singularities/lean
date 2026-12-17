module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Kinetic focusing in physical variables

Standalone comparator input for Theorem 1, its derivative consequences and
Remark 2 in *Finite-time singularities with finite energy for the Landau–Coulomb
equation* (16 December 2026). The only imports are from Mathlib. This exercise
leaves the proof of `LandauChallenge.manuscript` to `Solution.lean` and is
outside the library and its default build.

The time domain is [0,1). At its initial endpoint the time derivative is
taken from the right. All velocity and phase integrals use Lebesgue measure.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Asymptotics
open scoped ContDiff Real RealInnerProductSpace SchwartzMap

namespace LandauChallenge

/-- Both position and velocity belong to Euclidean three-space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Phase space with the product norm for classical derivatives. -/
abbrev X := V × V

/-- A time-dependent density. Only times in [0,1) enter the equation. -/
abbrev Gas := ℝ → V → V → ℝ

/-- The Japanese bracket. -/
def bracket (z : V) := Real.sqrt (1 + ‖z‖ ^ 2)

/-- Logarithmic weight. -/
def L (r : ℝ) := Real.log (Real.exp 1 + r)

/-- Velocity tail. -/
def B (r : ℝ) := 1 / (r ^ 2 * L r ^ (3 / 4 : ℝ))

/-- Inverse spatial width. -/
def D (r : ℝ) := r * L r ^ (1 / 4 : ℝ)

/-- Spatial profile ⟨y⟩⁻¹⁰. -/
def Phi (y : V) : ℝ := 1 / (1 + ‖y‖ ^ 2) ^ 5

/-- The unit-amplitude profile from (1.2). -/
def P (y v : V) := B (bracket v) * Phi (D (bracket v) • y) * Real.exp (1 - bracket y)

/-- Initial data in physical coordinates. -/
def initial (ε : ℝ) (z : X) := ε * P (z.1 + z.2) z.2

/-- Coordinate unit vector. -/
def e (i : Fin 3) : V := EuclideanSpace.single i 1

/-- Coulomb kernel entry. Its value at zero has no effect on the integral. -/
def K (z : V) (i j : Fin 3) : ℝ :=
  ‖z‖⁻¹ * ((if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2)

/-- Partial derivative in time at fixed (x,v). -/
def dt (f : Gas) (t : ℝ) (x v : V) := derivWithin (fun r => f r x v) (Ico 0 1) t

/-- The streaming term v ⋅ ∇ₓ f. -/
def stream (f : Gas) (t : ℝ) (x v : V) := fderiv ℝ (fun y => f t y v) x v

/-- The Landau–Coulomb equation (1.1), with absolute convergence of each entry. -/
def Equation (f : Gas) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
    (∀ i j, Integrable (fun w => K (v - w) i j * f t x w)) ∧
    dt f t x v + stream f t x v =
      (∑ i, ∑ j, (∫ w, K (v - w) i j * f t x w) *
        fderiv ℝ (fderiv ℝ (f t x)) v (e i) (e j)) + 8 * π * f t x v ^ 2

/-- Uniqueness among nonnegative classical solutions with a bound on each slab. -/
def Unique (ε : ℝ) (f : Gas) : Prop :=
  ∀ g : Gas, (∀ x v, g 0 x v = initial ε (x, v)) →
    (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ g t x v) →
    DifferentiableOn ℝ (fun p : ℝ × X => g p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ) →
    (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, ContDiff ℝ 2 (g t x)) → Equation g →
    (∀ T ∈ Ico (0 : ℝ) 1, ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      g t x v ≤ A * P (x + (1 - t) • v) v) →
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, g t x v = f t x v

/-- H² is the Fourier-defined order-two Bessel potential space on Euclidean ℝ⁶. -/
abbrev H2 := BesselPotentialSpace (WithLp 2 X) ℂ 2 2

/-- Identify a classical function with its distribution on all Schwartz tests. -/
def Represents (F : X → ℝ) (u : H2) : Prop :=
  ∀ φ : 𝓢(WithLp 2 X, ℂ), u.toDistr φ = ∫ z : WithLp 2 X, φ z * (F z.ofLp : ℂ)

/-- The Cᵦ² norm is the maximum of the uniform bounds through order two. -/
def CbTwo (F : X → ℝ) (A : ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ∀ j : ℕ, j ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ A

/-- The initial datum and the two initial norms. -/
def InitialBounds (ε C : ℝ) : Prop :=
  (∀ z, 0 < initial ε z) ∧ AnalyticOnNhd ℝ (initial ε) univ ∧
  ∃ u : H2, Represents (initial ε) u ∧ ∃ A : ℝ, CbTwo (initial ε) A ∧ ‖u‖ + A ≤ C * ε

/-- Conservation of a prescribed velocity moment, including absolute convergence. -/
def Conserves (ε : ℝ) (F : X → ℝ) (ψ : V → ℝ) : Prop :=
  Integrable (fun z : X => ψ z.2 * F z) (volume.prod volume) ∧
    (∫ z : X, ψ z.2 * F z ∂volume.prod volume) =
      ∫ z : X, ψ z.2 * initial ε z ∂volume.prod volume

/-- Mass, each component of momentum and twice the kinetic energy. -/
def Conservation (ε : ℝ) (F : X → ℝ) : Prop :=
  Conserves ε F (fun _ => 1) ∧ (∀ i : Fin 3, Conserves ε F (fun v => v i)) ∧
    Conserves ε F (fun v => ‖v‖ ^ 2)

/-- Uniform bound on absolute entropy and the second spatial moment. -/
def Moments (f : Gas) : Prop :=
  ∃ A : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
    let S := fun z : X => f t z.1 z.2 * |Real.log (f t z.1 z.2)|
    let Y := fun z : X => ‖z.1‖ ^ 2 * f t z.1 z.2
    Integrable S (volume.prod volume) ∧ Integrable Y (volume.prod volume) ∧
      (∫ z, S z ∂volume.prod volume) ≤ A ∧ (∫ z, Y z ∂volume.prod volume) ≤ A

/-- Strong convergence to F in Cᵦ¹ and velocity-energy weighted L¹. -/
def Trace (f : Gas) (F : X → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧
    (∀ j : ℕ, j ≤ 1 →
      (∃ A : ℝ, ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ A) ∧
      TendstoUniformly (fun t z => iteratedFDeriv ℝ j (fun q : X => f t q.1 q.2) z)
        (iteratedFDeriv ℝ j F) (𝓝[<] 1)) ∧
    Integrable (fun z : X => (1 + ‖z.2‖ ^ 2) * F z) (volume.prod volume) ∧
    Tendsto (fun t => ∫ z : X, (1 + ‖z.2‖ ^ 2) * |f t z.1 z.2 - F z| ∂volume.prod volume)
      (𝓝[<] 1) (𝓝 0)

/-- Density. -/
def rho (h : V → ℝ) := ∫ v, h v

/-- Bulk velocity. -/
def bulk (h : V → ℝ) := (rho h)⁻¹ • ∫ v, h v • v

/-- Temperature. -/
def theta (h : V → ℝ) := (3 * rho h)⁻¹ * ∫ v, ‖v - bulk h‖ ^ 2 * h v

/-- Each field is well-defined and the density and temperature are positive. -/
def Fields (h : V → ℝ) : Prop :=
  Integrable h ∧ Integrable (fun v => h v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * h v) ∧
  Integrable (fun v => ‖v - bulk h‖ ^ 2 * h v) ∧ 0 < rho h ∧ 0 < theta h

/-- The velocity distribution at the rescaled position b. -/
def H (b z : V) := (1 / ‖z‖ ^ 2) * Phi (‖z‖ • (b + z))

/-- The three hydrodynamic limits in (1.4), with ℓ = (1−t)M(1−t). -/
def Hydrodynamics (M : ℝ → ℝ) (ε : ℝ) (f : Gas) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, Fields (f t x)) ∧
  ∀ b : V, Fields (H b) ∧
    Tendsto (fun t : ℝ =>
      let m := M (1 - t)
      let h := f t (((1 - t) * m) • b)
      (rho h / (ε * m * L m ^ (-(3 / 4 : ℝ))), m⁻¹ • bulk h, theta h / m ^ 2))
      (𝓝[<] 1) (𝓝 (rho (H b), bulk (H b), theta (H b))) ∧
    (b ≠ 0 → ⟪b, bulk (H b)⟫ < 0)

/-- The three leading-order coefficients in (1.5) and (1.6). -/
def Singularities (M : ℝ → ℝ) (ε c : ℝ) (f : Gas) (F : X → ℝ) : Prop :=
  let k₀ := 105 * π ^ 2 / 32
  Tendsto (fun t => deriv (fun r => f r 0 0) t / Real.log (M (1 - t)) ^ (1 / 4 : ℝ))
    (𝓝[<] 1) (𝓝 (-32 * π * c * ε ^ 2)) ∧
  (∀ a b : V, Tendsto (fun t =>
    fderiv ℝ (fderiv ℝ (fun x => f t x 0)) 0 a b / √(Real.log (M (1 - t))))
      (𝓝[<] 1) (𝓝 (4 * k₀ * c * ε ^ 2 * ⟪a, b⟫))) ∧
  (∀ a : V, ‖a‖ = 1 → Tendsto (fun h : ℝ =>
    fderiv ℝ (fun x => F (x, 0)) (h • a) a / (h * √(Real.log (1 / h))))
      (𝓝[>] 0) (𝓝 (4 * k₀ * c * ε ^ 2)))

/-- Supremum in the two physical variables. -/
def supNorm (q : V → V → ℝ) := ⨆ z : X, |q z.1 z.2|

/-- The post-theorem estimates and obstructions to differentiable extensions. -/
def Breakdown (M : ℝ → ℝ) (ε A : ℝ) (f : Gas) (F : X → ℝ) : Prop :=
  let T := fun t x v => dt f t x v + stream f t x v
  let bounded := fun q : V → V → ℝ => BddAbove (range (fun z : X => |q z.1 z.2|))
  (∀ t ∈ Ico (0 : ℝ) 1, bounded (dt f t) ∧ bounded (T t) ∧ bounded (stream f t)) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, supNorm (stream f t) ≤ A * ε) ∧
  ((fun t => supNorm (dt f t)) =Θ[𝓝[<] 1] (fun t => supNorm (T t))) ∧
  ((fun t => supNorm (T t)) =Θ[𝓝[<] 1]
    (fun t => ε ^ 2 * Real.log (M (1 - t)) ^ (1 / 4 : ℝ))) ∧
  (¬ DifferentiableAt ℝ (fderiv ℝ (fun x : V => F (x, 0))) 0) ∧
  ∀ G : ℝ × X → ℝ, (∀ᶠ r in 𝓝[<] (1 : ℝ), G (r, 0) = f r 0 0) →
    ¬ DifferentiableAt ℝ G (1, 0)

/-- The full physical conclusion for a single solution, trace and coefficient. -/
structure Solution (M : ℝ → ℝ) (ε C A : ℝ) (f : Gas) (F : X → ℝ) (c : ℝ) : Prop where
  data : ∀ x v, f 0 x v = initial ε (x, v)
  positive : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 < f t x v
  bounded : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, f t x v ≤ C * ε
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × X => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ)
  equation : Equation f
  sobolev : ∃ u : Ico (0 : ℝ) 1 → H2, Continuous u ∧
    ∀ t : Ico (0 : ℝ) 1, Represents (fun z => f t z.1 z.2) (u t)
  regular : ∀ t ∈ Ico (0 : ℝ) 1, ∃ B₀ : ℝ, CbTwo (fun z => f t z.1 z.2) B₀
  profile : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, |f t x v / (ε * P (x + (1 - t) • v) v) - 1| ≤
    C * ε * (bracket v) ^ (-(1 / 2 : ℝ))
  unique : Unique ε f
  conserved : ∀ t ∈ Ico (0 : ℝ) 1, Conservation ε (fun z => f t z.1 z.2)
  moments : Moments f
  trace : Trace f F
  terminal : (∀ z, 0 < F z) ∧ Conservation ε F
  hydro : Hydrodynamics M ε f
  coefficient : 0 < c ∧ |c + deriv B 1| ≤ C * ε
  singular : Singularities M ε c f F
  breakdown : Breakdown M ε A f F

/-- Theorem 1. The profile and norm constants, the amplitude threshold and
the velocity scale are fixed before the amplitude is chosen. -/
def KineticFocusing : Prop :=
  ∃ M : ℝ → ℝ, (∀ s : ℝ, 0 < s → 0 < M s ∧ s * M s * D (M s) = 1 ∧
    ∀ m : ℝ, 0 < m → s * m * D m = 1 → M s = m) ∧
  ∃ ε₀ C A : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < A ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    InitialBounds ε C ∧ ∃ f F c, Solution M ε C A f F c

open FourierTransform
open scoped ENNReal

/-- Square integrability of the homogeneous spatial Fourier multiplier,
integrated also in the velocity variable. -/
def Mixed (σ : ℝ) (F : X → ℝ) : Prop :=
  Integrable (fun p : X => (‖p.1‖ ^ σ * ‖𝓕 (fun x : V => (F (x, p.2) : ℂ)) p.1‖) ^ 2)

/-- Large-velocity Coulomb integral of the spatial essential supremum.
An infinite value remains visible in the extended nonnegative reals. -/
def tail (F : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ v in {v : V | 1 < ‖v‖},
    ENNReal.ofReal (‖v‖⁻¹) * essSup (fun x : V => ‖F (x, v)‖ₑ) volume

/-- Remark 2. No time evolution or smoothness assumption enters the assertion. -/
def ExponentTwo : Prop :=
  ∀ σ : ℝ, 2 < σ → ∀ F : X → ℝ, 0 ≤ᵐ[volume] F →
    Integrable (fun z : X => ‖z.2‖ ^ 2 * F z) → Mixed σ F → tail F < ⊤

/-- The initial family from (1.2) demonstrates the strictness of the threshold.
The final clause also records its exact isotropic Sobolev regularity. -/
def Sharpness : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ z, 0 < initial ε z) ∧
    Integrable (fun z : X => ‖z.2‖ ^ 2 * initial ε z) ∧ tail (initial ε) = ⊤ ∧
    (∀ σ : ℝ, 0 ≤ σ → (Mixed σ (initial ε) ↔ σ ≤ 2)) ∧
    ∀ σ : ℝ, (∃ u : BesselPotentialSpace (WithLp 2 X) ℂ σ 2,
      ∀ φ : 𝓢(WithLp 2 X, ℂ), u.toDistr φ =
        ∫ z : WithLp 2 X, φ z * (initial ε z.ofLp : ℂ)) ↔ σ ≤ 2

/-- The two labelled assertions of the manuscript and sharpness for (1.2). -/
theorem manuscript : KineticFocusing ∧ ExponentTwo ∧ Sharpness := by
  sorry

end LandauChallenge
