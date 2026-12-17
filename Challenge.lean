module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite-time blow-up of time derivatives for the Boltzmann equation by kinetic focusing

Standalone comparator input for Theorem 1 (`theo:main`) and §6.
This exercise leaves the proof to `Solution.lean` and is outside the
library and its default build.

The scattering angle in (1.1) is θ. The folded density β includes the
azimuthal mass. The azimuth is sampled by
normalising the orthogonal projection of a uniform point in the unit
ball. Rotation invariance gives the uniform probability on the circle.

Positions and velocities lie in Euclidean three-space. The time
derivative at the ends of the slab is taken within the interval. The
norm of the joint Fréchet derivative controls every phase multi-index.
Sobolev norms use the Fourier character with factor 2π.
-/

@[expose] public section
noncomputable section
namespace BoltzmannChallenge
open MeasureTheory Set Filter Topology
open scoped Real RealInnerProductSpace ContDiff FourierTransform

/-- Three-dimensional Euclidean space. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Time, position, velocity, density. -/
abbrev Gas := ℝ → Vel → Vel → ℝ

/-- Grad's condition (C) expressed using the integral of a nonnegative function. -/
def AngularCutoff (β : ℝ → ℝ) : Prop :=
  0 < (∫⁻ θ in Ioc (0 : ℝ) (π / 2), ENNReal.ofReal (β θ)) ∧
  (∫⁻ θ in Ioc (0 : ℝ) (π / 2), ENNReal.ofReal (β θ)) < ⊤

/-- Condition (N), with a common upper constant on the two parts of the interval. -/
def AngularNoncutoff (β : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ θ₀ ∈ Ioc (0 : ℝ) (π / 2), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ᵐ θ ∂volume.restrict (Ioo 0 θ₀),
      c * θ ^ (-1 - 2 * s) ≤ β θ ∧ β θ ≤ C * θ ^ (-1 - 2 * s)) ∧
    (∀ᵐ θ ∂volume.restrict (Icc θ₀ (π / 2)), β θ ≤ C)

/-- Japanese bracket. -/
def bracket (v : Vel) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Effective kinetic exponent. -/
def d (γ s : ℝ) : ℝ := γ + 2 * s

/-- Highest order of time regularity asserted on the closed slab. -/
def k (p γ s : ℝ) : ℕ := ⌈p - 3 - d γ s⌉₊

/-- Power of the singularity. -/
def alpha (p γ s : ℝ) : ℝ := 3 + d γ s + (k p γ s : ℝ) - p

/-- Extra logarithm for a non-integrable angular law of order zero. -/
def nu (N : Bool) (s : ℝ) : ℕ := if N = true ∧ s = 0 then 1 else 0

/-- Gaussian tilt parameter in `eq:data`. -/
def tilt (p : ℝ) : ℝ := Real.sqrt (8 * ((⌈p⌉₊ : ℝ) + 2))

/-- Spatial decay exponent. -/
def m (p : ℝ) : ℝ := p + 8

/-- Transported coordinate Y. -/
def Y (t : ℝ) (x v : Vel) : Vel := x + (1 - t) • v

/-- Spatial bracket H. -/
def H (t : ℝ) (x v : Vel) : ℝ := bracket (Y t x v)

/-- Envelope W in `eq:data`. -/
def W (p : ℝ) : Gas := fun t x v => bracket v ^ (-p) * H t x v ^ (-m p)

/-- Free profile in `eq:data`, including the linear term in the exponent. -/
def free (p ε : ℝ) : Gas := fun t x v =>
  ε * bracket v ^ (-p) * Real.exp (-‖Y t x v‖ ^ 2 - tilt p * ⟪v, Y t x v⟫ / bracket v)

/-- The analytic initial datum. -/
def datum (p ε : ℝ) (x v : Vel) : ℝ := free p ε 0 x v

/-- Truncation in the final corollary. -/
def truncated (p ε R : ℝ) : Gas := fun t x v =>
  Real.exp (-(bracket v ^ 2) / R ^ 2) * free p ε t x v

/-- Singular rate with power a and logarithmic correction n. -/
def rate (a : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.log (1 / u) ^ n * (if 0 < a then u ^ (-a) else Real.log (1 / u))

/-- Time derivative at fixed phase point. -/
def timeD (i : ℕ) (f : Gas) : Gas := fun t x v => iteratedDeriv i (fun a => f a x v) t

/-- Time derivative within the closed time interval. -/
def slabD (i : ℕ) (f : Gas) : Gas :=
  fun t x v => iteratedDerivWithin i (fun a => f a x v) (Icc 0 2) t

/-- Joint phase derivative at a given time. -/
def phaseD (j : ℕ) (f : Gas) (t : ℝ) (x v : Vel) :=
  iteratedFDeriv ℝ j (fun z : Vel × Vel => f t z.1 z.2) (x, v)

/-- Total moment of a real observable of velocity, integrating over all phase space. -/
def moment (ψ : Vel → ℝ) (f : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, ψ z.2 * f t z.1 z.2

/-- Fourier transform in position followed by Fourier transform in velocity. -/
def phaseTransform (g : Vel × Vel → ℝ) (p : Vel × Vel) : ℂ :=
  𝓕 (fun v => 𝓕 (fun x => (g (x, v) : ℂ)) p.1) p.2

/-- Weight in the squared inhomogeneous Sobolev norm. -/
def normWeight (a : ℝ) (p : Vel × Vel) : ℝ :=
  (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ a

/-- Phase-space Sobolev membership for finite-mass densities. -/
def MemSobolev (a : ℝ) (g : Vel × Vel → ℝ) : Prop :=
  Integrable g ∧ MemLp g 2 ∧ Integrable (fun p => normWeight a p * ‖phaseTransform g p‖ ^ 2)

/-- Continuity in the Sobolev norm on the closed slab, expressed via squared distances. -/
def ContinuousSobolev (a : ℝ) (f : Gas) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 2, MemSobolev a (fun z => f t z.1 z.2)) ∧
  ∀ t ∈ Icc (0 : ℝ) 2, Tendsto (fun u => ∫ p, normWeight a p *
    ‖phaseTransform (fun z => f u z.1 z.2) p - phaseTransform (fun z => f t z.1 z.2) p‖ ^ 2)
      (𝓝[Icc 0 2] t) (𝓝 0)

/-- Inhomogeneous phase Sobolev norm on functions satisfying `MemSobolev`. -/
def phaseNorm (a : ℝ) (g : Vel × Vel → ℝ) : ℝ :=
  Real.sqrt (∫ p, normWeight a p * ‖phaseTransform g p‖ ^ 2)

/-- The measure β(θ) dθ on the physical interval of the folded kernel. -/
def angular (β : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) (π / 2))).withDensity (fun θ => ENNReal.ofReal (β θ))

/-- Azimuthal probability law perpendicular to e. The value at e = 0
does not affect the integral in w. -/
def azimuth (e : Vel) : Measure Vel :=
  let B := Metric.ball (0 : Vel) 1
  let P : Measure Vel := (volume B)⁻¹ • volume.restrict B
  P.map (fun y => NormedSpace.normalize (y - (⟪e, y⟫ / ‖e‖ ^ 2) • e))

/-- Scattering direction for a given relative velocity, polar angle and azimuth.
It is a unit vector for nonzero z and a unit azimuth e perpendicular to z. -/
def direction (z : Vel) (θ : ℝ) (e : Vel) : Vel :=
  Real.cos θ • NormedSpace.normalize z + Real.sin θ • e

/-- First outgoing velocity. -/
def postV (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)

/-- Second outgoing velocity. -/
def postW (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)

/-- Absolute convergence of the gain and loss for a finite angular measure. -/
def FiniteCollision (γ : ℝ) (μ : Measure ℝ) (g : Vel → ℝ) (v : Vel) : Prop :=
  (∫⁻ w : Vel, ∫⁻ θ, ∫⁻ e,
    let σ := direction (v - w) θ e
    ENNReal.ofReal (|‖v - w‖ ^ γ| *
      (|g (postW v w σ) * g (postV v w σ)| + |g w * g v|)) ∂azimuth (v - w) ∂μ) < ⊤

/-- The scattering integral of §1 with averaging in azimuth performed first. -/
def Q (γ : ℝ) (μ : Measure ℝ) (g : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ w : Vel, ‖v - w‖ ^ γ * ∫ θ, (∫ e,
    let σ := direction (v - w) θ e
    g (postW v w σ) * g (postV v w σ) - g w * g v ∂azimuth (v - w)) ∂μ

/-- Angular cutoff uses the full integral. In (N) the value is the limit
of the integrals for θ ≥ h as h decreases to zero. -/
def CollisionValue (γ : ℝ) (N : Bool) (β : ℝ → ℝ) (g : Vel → ℝ) (v : Vel) (q : ℝ) : Prop :=
  if N then
    (∀ h ∈ Ioc (0 : ℝ) (π / 2), FiniteCollision γ ((angular β).restrict (Ici h)) g v) ∧
      Tendsto (fun h => Q γ ((angular β).restrict (Ici h)) g v) (𝓝[>] 0) (𝓝 q)
  else FiniteCollision γ (angular β) g v ∧ Q γ (angular β) g v = q

/-- Open spacetime slab on which the equation is tested. -/
def openSlab : Set (ℝ × Vel × Vel) := Ioo (0 : ℝ) 2 ×ˢ univ

/-- Transport derivative of a spacetime test function. -/
def transportTest (φ : ℝ × Vel × Vel → ℝ) (z : ℝ × Vel × Vel) : ℝ :=
  fderiv ℝ φ z (1, z.2.2, 0)

/-- Distributional form of the transport equation with source Q. -/
def Distributional (f Q : Gas) : Prop :=
  ∀ φ : ℝ × Vel × Vel → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openSlab →
    IntegrableOn (fun z => f z.1 z.2.1 z.2.2 * transportTest φ z) openSlab ∧
    IntegrableOn (fun z => Q z.1 z.2.1 z.2.2 * φ z) openSlab ∧
    (∫ z in openSlab, f z.1 z.2.1 z.2.2 * transportTest φ z) +
      (∫ z in openSlab, Q z.1 z.2.1 z.2.2 * φ z) = 0

/-- A nonnegative distributional solution of (1.1) with the prescribed
initial values. Its collision term is given by the scattering formula at
every time in S, including one-sided derivatives at the ends of the slab. -/
def Solution (γ : ℝ) (N : Bool) (β : ℝ → ℝ) (g : Vel → Vel → ℝ) (f : Gas)
    (S : Set ℝ) : Prop :=
  (∀ x v, f 0 x v = g x v) ∧
  (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v) ∧
  ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) ∧
  ∃ q : Gas, Distributional f q ∧ ∀ t ∈ S, ∀ x v,
    CollisionValue γ N β (f t x) v (q t x v) ∧
    HasDerivWithinAt (fun u => f u (x + (u - t) • v) v) (q t x v) (Icc 0 2) t

/-- Classical competitors in §6. No constant in the decay bound is
fixed before the competing solution is quantified. -/
def UniqueSolution (p γ : ℝ) (N : Bool) (β : ℝ → ℝ) (g : Vel → Vel → ℝ) (f : Gas) : Prop :=
  ∀ T ∈ Icc (0 : ℝ) 2, ∀ h : Gas,
    (∀ x v, h 0 x v = g x v) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ h t x v) →
    ContinuousOn (fun z : ℝ × Vel × Vel => h z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x v, ∃ q : ℝ,
      CollisionValue γ N β (h t x) v q ∧
      HasDerivAt (fun u => h u (x + (u - t) • v) v) q t) →
    (N = true → ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x, ContDiff ℝ 2 (h t x)) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v ≤ B * W p t x v) →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v = f t x v

/-- Conservation of one velocity observable on the closed time interval,
including absolute convergence of all the moments being compared. -/
def Conserves (f : Gas) (ψ : Vel → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, Integrable (fun z : Vel × Vel => ψ z.2 * f t z.1 z.2) ∧
    moment ψ f t = moment ψ f 0

/-- Joint smoothness away from the focus, with one-sided derivatives at 0 and 2. -/
def SmoothOffFocus (f : Gas) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
    ((Icc (0 : ℝ) 2 \ {1}) ×ˢ univ)

/-- Closed-slab mixed regularity in `theo:main` (ii). -/
structure PhaseRegular (k : ℕ) (f : Gas) : Prop where
  /-- The derivatives in time really exist, also at the focus. -/
  time : ∀ x v, ContDiffOn ℝ k (fun t => f t x v) (Icc 0 2)
  /-- Each of those time derivatives is smooth in both phase variables. -/
  phase : ∀ i ≤ k, ∀ t ∈ Icc (0 : ℝ) 2,
    ContDiff ℝ ∞ (fun z : Vel × Vel => slabD i f t z.1 z.2)
  /-- Joint continuity in all variables. -/
  joint : ∀ i ≤ k, ∀ j : ℕ,
    ContinuousOn (fun z : ℝ × Vel × Vel => phaseD j (slabD i f) z.1 z.2.1 z.2.2)
      (Icc (0 : ℝ) 2 ×ˢ univ)

/-- The uniform nonlinear error and solution bound in `eq:approx`.
The comparison profile g may also be a truncated free profile. -/
def Approximation (p ε : ℝ) (k : ℕ) (C : ℕ → ℝ) (f g : Gas) : Prop :=
  ∀ i ≤ k, ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v : Vel,
    ‖phaseD j (slabD i f) t x v‖ + ε⁻¹ * ‖phaseD j (slabD i (f - g)) t x v‖ ≤
      C j * ε * bracket v ^ i * W p t x v

/-- The signed two-sided estimate in `eq:blow`. -/
def Blowup (a : ℝ) (n k : ℕ) (ε δ c C : ℝ) (f : Gas) : Prop :=
  ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
    c * ε ^ 2 * rate a n u ≤ -timeD (k + 1) f (1 - u) x v ∧
    -timeD (k + 1) f (1 - u) x v ≤ C * ε ^ 2 * rate a n u

/-- An integral bound that includes absolute convergence. -/
def BoundedIntegral {E : Type*} [MeasureSpace E] (g : E → ℝ) (B : ℝ) : Prop :=
  Integrable g ∧ (∫ z, g z) ≤ B

/-- The conserved quantities and the global and local bounds in §1. -/
def MomentBounds (f : Gas) : Prop :=
  Conserves f (fun _ => 1) ∧
  (∀ i : Fin 3, Conserves f (fun v => v i)) ∧
  Conserves f (fun v => ‖v‖ ^ 2) ∧
  ∃ B D M E : ℝ, ∀ t ∈ Icc (0 : ℝ) 2,
    BoundedIntegral (fun z : Vel × Vel => ‖z.1‖ ^ 2 * f t z.1 z.2) B ∧
    BoundedIntegral (fun z : Vel × Vel => f t z.1 z.2 * |Real.log (f t z.1 z.2)|) D ∧
    ∀ x, BoundedIntegral (f t x) M ∧ BoundedIntegral (fun v => ‖v‖ ^ 2 * f t x v) E

/-- Theorem 1 (i)–(iii), including classical validity at time one if k
is positive, and the uniqueness proposition of §6. -/
def Focusing (p γ s : ℝ) (N : Bool) (β : ℝ → ℝ) : Prop :=
  ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
    (∀ j, 0 < A j) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    (∀ x v, 0 < datum p ε x v) ∧
    AnalyticOnNhd ℝ (fun z : Vel × Vel => datum p ε z.1 z.2) univ ∧
    ∃ f : Gas,
      Solution γ N β (datum p ε) f {t ∈ Icc (0 : ℝ) 2 | t ≠ 1 ∨ 1 ≤ k p γ s} ∧
      (∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v, 0 < f t x v) ∧
      SmoothOffFocus f ∧ MomentBounds f ∧
      PhaseRegular (k p γ s) f ∧ Approximation p ε (k p γ s) A f (free p ε) ∧
      (∀ a : ℝ, 0 ≤ a → ContinuousSobolev a f) ∧
      Blowup (alpha p γ s) (nu N s) (k p γ s) ε δ c C f ∧
      UniqueSolution p γ N β (datum p ε) f

/-- For fixed R every mixed phase and time derivative decays faster
than every inverse polynomial in the phase variables. -/
def Rapid (f : Gas) : Prop :=
  ∀ i j M : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ z : Vel × Vel,
    (1 + ‖z.1‖ + ‖z.2‖) ^ M * ‖phaseD j (slabD i f) t z.1 z.2‖ ≤ B

/-- The corollary in §6, with the final large-R estimate uniform in ε. -/
def SchwartzApproximation (p γ s : ℝ) (N : Bool) (β : ℝ → ℝ) : Prop :=
  ∃ ε₀ c C : ℝ, ∃ F : ℝ → ℝ → Gas, 0 < ε₀ ∧ 0 < c ∧ 0 < C ∧
    (∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      Solution γ N β (truncated p ε R 0) (F R ε) (Icc 0 2) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => F R ε z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) ∧
      Rapid (F R ε)) ∧
    (∀ a : ℝ, 0 ≤ a → ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ContinuousSobolev a (F R ε) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, phaseNorm a (fun z => F R ε t z.1 z.2) ≤ B * ε) ∧
    (∀ᶠ R : ℝ in atTop, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      c * ε ^ 2 * rate (alpha p γ s) (nu N s) (1 / R) ≤
        -timeD (k p γ s + 1) (F R ε) (1 - 1 / R) 0 0 ∧
        -timeD (k p γ s + 1) (F R ε) (1 - 1 / R) 0 0 ≤
          C * ε ^ 2 * rate (alpha p γ s) (nu N s) (1 / R))

/-- Theorem 1, applied to a folded angular density in the original
polar-angle coordinates. This includes the uniqueness proposition and
the corollary about approximation by Schwartz data in §6. -/
theorem finite_time_focusing :
    ∀ (p γ s : ℝ) (N : Bool) (β : ℝ → ℝ),
      5 < p → -3 < γ → γ ≤ 1 → 0 ≤ s → s < 1 →
      AEMeasurable β (volume.restrict (Ioc (0 : ℝ) (π / 2))) →
      (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (π / 2)), 0 ≤ β θ) →
      (N = true → AngularNoncutoff β s) →
      (N = false → s = 0 ∧ AngularCutoff β) →
      Focusing p γ s N β ∧
      SchwartzApproximation p γ s N β := by
  sorry

end BoltzmannChallenge
