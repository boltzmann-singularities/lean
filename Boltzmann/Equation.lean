module

public import Boltzmann.Collision.Gain
public import Boltzmann.Estimates
public import Boltzmann.Data.Weak

/-!
# The collision equation at ordinary times and through the focus

`eq:boltz` (1.1) is written with angular law β(θ)dθ and probability measure
in the azimuth. `HasCollision` specifies the limit of finite integrals
in the original scattering variables. Truncating the half-angle tangent
at h is the same as truncating θ at 2 arctan h. `ClassicalAt` uses the
derivative along the characteristic, taken within the time slab.
`Solves` includes the distributional equation also at the singular time.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Absolute integrability of both the gain and loss for a truncated kernel. -/
def FiniteScattering (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) : Prop :=
  (∫⁻ w : Vel, ∫⁻ ρ, ∫⁻ ω,
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    ENNReal.ofReal (|a ‖v - w‖| *
      (|g (postW v w σ) * h (postV v w σ)| + |g w * h v|)) ∂azimuth (v - w) ∂μ) < ∞

/-- Finite angular truncations converge to the collision value q.
The azimuthal integral in each truncation is innermost. -/
def HasCollision (γ : ℝ) (μ : Measure ℝ) (g : Vel → ℝ) (v : Vel) (q : ℝ) : Prop :=
  (∀ h : ℝ, 0 < h → FiniteScattering (fun r => r ^ γ) (μ.restrict (Icc h 1)) g g v) ∧
  Tendsto (fun h : ℝ => scatteringIntegral (fun r => r ^ γ)
    (μ.restrict (Icc h 1)) g g v) (𝓝[>] 0) (𝓝 q)

/-- The Boltzmann equation at a point. The right or left derivative is used
at endpoints of the interval. -/
structure ClassicalAt (γ : ℝ) (μ : Measure ℝ) (f : Gas) (T t : ℝ) (x v : Vel) : Prop where
  /-- The Carleman expression equals the limit in the original collision variables. -/
  collision : HasCollision γ μ (f t x) v (Boltzmann.collision γ μ (f t x) (f t x) v)
  /-- Derivative following a free particle. -/
  transport : HasDerivWithinAt (fun a => f a (x + (a - t) • v) v)
    (Boltzmann.collision γ μ (f t x) (f t x) v) (Icc 0 T) t

/-- The nonlinear source in the transport equation. -/
def source (γ : ℝ) (μ : Measure ℝ) (f : Gas) : Gas :=
  fun t x v => collision γ μ (f t x) (f t x) v

/-- A nonnegative solution with the prescribed datum, classical off the
focus and distributional on the whole open time interval. -/
structure Solves (γ : ℝ) (μ : Measure ℝ) (g : Vel → Vel → ℝ) (f : Gas) : Prop where
  /-- Initial value everywhere in phase space. -/
  initial : ∀ x v, f 0 x v = g x v
  /-- Nonnegativity includes the singular time. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v
  /-- Continuity up to both boundaries. -/
  continuous : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ)
  /-- Distributional identity with locally integrable pairings. -/
  weak : Distributional f (source γ μ f)
  /-- Classical identity away from t = 1. -/
  classical : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v, ClassicalAt γ μ f 2 t x v

/-- Competitors in the uniqueness result in §6. No common bound on the
weight quotient is imposed. The classical equation is required off t = 1. -/
structure Competitor (p γ : ℝ) (μ : Measure ℝ) (N : Bool)
    (g : Vel → Vel → ℝ) (T : ℝ) (f : Gas) : Prop where
  /-- Agreement with the initial condition at every point. -/
  initial : ∀ x v, f 0 x v = g x v
  /-- Nonnegative solution on an initial interval. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ f t x v
  /-- Joint continuity, also across time one. -/
  continuous : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ univ)
  /-- Classical derivative along every free characteristic. -/
  classical : ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x v, ClassicalAt γ μ f T t x v
  /-- Local velocity Hessian regularity when the angular mass is infinite. -/
  velocity : N = true → ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x, ContDiff ℝ 2 (f t x)
  /-- The bound can depend on the competing solution. -/
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, f t x v ≤ B * W p t x v

/-- Uniqueness on every closed initial interval, hence on any initial subinterval. -/
def UniqueSolution (p γ : ℝ) (μ : Measure ℝ) (N : Bool) (g : Vel → Vel → ℝ)
    (f : Gas) : Prop :=
  ∀ T ∈ Icc (0 : ℝ) 2, ∀ h : Gas, Competitor p γ μ N g T h →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v = f t x v

end Boltzmann
