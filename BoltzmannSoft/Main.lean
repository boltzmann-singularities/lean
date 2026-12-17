module

public import BoltzmannSoft.Comparison.Data
public import BoltzmannSoft.Phase.TimeTransport
public import BoltzmannSoft.Singularity.Solution
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The statement of Theorem 1

The definitions `InitialRegularity`, `FocusingSolution` and
`FocusingStatement` spell out `theo:main` (1.1)–(1.4).
The amplitude depends on γ and T alone. A single representative works on
the entire continuation interval. For γ > −2 this means the half-line,
and otherwise we construct on [0, max 2 T] and restrict to [0,T].
The uniqueness clause only requires the competing solution to preserve
mass. The derivative in the PDE at time zero is taken from the right.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannSoft

/-- Explicit ε₀ in Theorem 1. The time input drops out when −2 < γ < 0. -/
def amplitudeThreshold (γ T : ℝ) : ℝ :=
  (1 / 16) / lineBound γ (max 2 T) (min 1 (3 + γ) / 2)

/-- The parameters supplied by the user of the theorem. The harmless
enlargement of short slabs keeps a fixed neighbourhood of time one. -/
def parameters {γ : ℝ} (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) (b : AngularKernel) : Kernel :=
  ⟨γ, hγ, hneg, max 2 T, le_max_left _ _, b⟩

/-- Positivity and regularity of (1.2), including the critical
inhomogeneous Sobolev order in all six phase variables. -/
structure InitialRegularity (k : Kernel) (d : ℝ) : Prop where
  /-- Strict positivity at all phase points. -/
  positive : ∀ x v, 0 < datum k d x v
  /-- Joint real analyticity. -/
  analytic : AnalyticOnNhd ℝ (fun z : Vel × Vel => datum k d z.1 z.2) univ
  /-- Membership in the critical phase Sobolev space. -/
  sobolev : IntegrablePhaseSobolev (sobolevIndex k) (fun z => datum k d z.1 z.2)

/-- All solution clauses of Theorem 1, with the same witness for every
time, compact subinterval, spatial neighbourhood, cutoff and exponent. -/
structure FocusingSolution (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- The prescribed initial values hold everywhere. -/
  initial : ∀ x v, f 0 x v = datum k d x v
  /-- Joint continuity including time one and both endpoints of a finite interval. -/
  continuous : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
    (solutionTimes k ×ˢ univ)
  /-- The conservative mild equation on each compact slab through the initial time. -/
  extension : ∀ T : ℝ, inTime k T → ConservativeMildOn k d T f
  /-- Positivity and the bound by twice the initial velocity profile. -/
  bounds : ∀ t ∈ solutionTimes k, ∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * profile k v
  /-- Joint smoothness up to the initial time, before focusing. -/
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ)
  /-- Strong continuity in the critical phase Sobolev norm. -/
  sobolev : PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Ico 0 1)
  /-- Both velocity integrals in (1.1) exist at every point away from time one. -/
  collision : ∀ t ∈ solutionTimes k, t ≠ 1 → ∀ x v,
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)
  /-- The classical equation (1.1), with the right derivative at zero. -/
  equation : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
    derivWithin (fun s => f s x v) (Ico 0 1) t + ⟪v, gradient (fun p => f t p v) x⟫ =
      gain k f f t x v - f t x v * loss k f t x v
  /-- Finite mass, kinetic energy, spatial second moment and absolute entropy. -/
  integrals : ∀ t ∈ solutionTimes k,
    let g := fun z : Vel × Vel => f t z.1 z.2
    Integrable g (volume.prod volume) ∧
    Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
    Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
    Integrable (fun z => g z * Real.log (g z)) (volume.prod volume)
  /-- Agreement almost everywhere on every slice with each nonnegative
  mass-preserving mild competitor. -/
  unique : ∀ T : ℝ, inTime k T → ∀ g : Gas, MassMildOn k d T g →
    ∀ t ∈ Icc 0 T, (fun z : Vel × Vel => f t z.1 z.2) =ᵐ[volume.prod volume]
      (fun z => g t z.1 z.2)
  /-- The two one-sided limits at the origin in (1.3). -/
  breakdown : PointwiseBreakdown k f
  /-- Divergence of the particle density at the origin. -/
  density_limit : Tendsto (fun t => density f t 0) (𝓝[<] 1) atTop
  /-- Unboundedness of the indicated spatial derivative at zero velocity
  in every neighbourhood of the focus. -/
  spatial : SpatialBreakdown k f
  /-- Localised mixed-norm blow-up (1.4), including finiteness at every earlier time. -/
  localised : SpatialSobolevBreakdown k f

/-- **Theorem 1.** For every finite T > 1 the explicit positive threshold
is fixed before choosing the scattering kernel. The construction gives
all future times simultaneously if γ > −2. -/
def FocusingStatement : Prop :=
  ∀ (γ : ℝ) (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ), 1 < T →
    0 < amplitudeThreshold γ T ∧
    ∀ (b : AngularKernel) (d : ℝ), 0 < d → d ≤ amplitudeThreshold γ T →
      let k := parameters hγ hneg T b
      InitialRegularity k d ∧ ∃ f, FocusingSolution k d f

/-- The global case of Theorem 1, with the half-line made explicit. -/
def GlobalFocusingStatement : Prop :=
  ∀ (γ : ℝ) (hγ : -2 < γ) (hneg : γ < 0),
    0 < amplitudeThreshold γ 2 ∧
    ∀ (b : AngularKernel) (d : ℝ), 0 < d → d ≤ amplitudeThreshold γ 2 →
      let k := parameters (by linarith) hneg 2 b
      solutionTimes k = Ici 0 ∧ InitialRegularity k d ∧ ∃ f, FocusingSolution k d f

end BoltzmannSoft
