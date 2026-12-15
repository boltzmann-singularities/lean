module

public import BoltzmannBlowup.Comparison.Representative
public import BoltzmannBlowup.Phase.TimeTransport
public import BoltzmannBlowup.Spatial.Solution
public import BoltzmannBlowup.Singularity.Nonlinear
public import BoltzmannBlowup.Sobolev.Blowup
public import BoltzmannBlowup.Sobolev.Holder

/-!
# Theorem 1 and Remark 2

The data and solution clauses of `theo:main` are grouped separately.
All properties in `FocusingSolution` concern a single representative on
the whole future half-line. `FocusingStatement` and
`FocusingWithSobolevLoss` use the same explicit amplitude threshold for
all kernels. Characteristic differentiation at the initial boundary is
relative to the time interval. The spatial obstruction is witnessed on
the first coordinate axis, a subset of the neighbourhoods in Theorem 1.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

/-- Initial regularity of the prescribed datum (1.2), including the
non-integer order of the phase Sobolev norm. -/
structure InitialRegularity (k : Kernel) (d : ℝ) : Prop where
  /-- Strict positivity everywhere. -/
  positive : ∀ x v, 0 < datum k d x v
  /-- Real analyticity jointly in space and velocity. -/
  analytic : AnalyticOnNhd ℝ (fun z : Vel × Vel => datum k d z.1 z.2) univ
  /-- The indicated integer order of differentiability. -/
  differentiable : ContDiff ℝ (⌊degree k / widthExponent k⌋₊ : ℕ)
    (fun z : Vel × Vel => datum k d z.1 z.2)
  /-- Global bounds on all phase derivatives up to that order. -/
  bounded : ∀ j : ℕ, j ≤ ⌊degree k / widthExponent k⌋₊ →
    ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (fun p : Vel × Vel => datum k d p.1 p.2) z‖ ≤ M
  /-- Full inhomogeneous Sobolev membership in six variables. -/
  sobolev : IntegrablePhaseSobolev (sobolevIndex k) (fun z => datum k d z.1 z.2)

/-- The spatial obstruction of Theorem 1 along the first coordinate
axis at zero velocity, at points arbitrarily close to the focus. -/
def SpatialBreakdown (k : Kernel) (f : Gas) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
    ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv (differenceOrder k) (firstAxisTrace f t) r|

/-- The solution, continuation, uniqueness and singularity assertions
of Theorem 1. The solution remains smooth up to the initial boundary. -/
structure FocusingSolution (k : Kernel) (d : ℝ) (f : Gas) : Prop where
  /-- Initial values hold at every phase point. -/
  initial : ∀ x v, f 0 x v = datum k d x v
  /-- The same representative solves the conservative mild problem on every finite time interval. -/
  extension : ∀ T : ℝ, ConservativeMildOn k d T f
  /-- Positivity and the pointwise bound, also on the continuation. -/
  bounds : ∀ t ∈ Ici (0:ℝ), ∀ x v, 0 < f t x v ∧ f t x v ≤ 2 * d * profile k v
  /-- Joint smoothness before the focusing time. -/
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Ico 0 1 ×ˢ univ)
  /-- Continuity into the phase Sobolev space with the initial exponent. -/
  sobolev : PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Ico 0 1)
  /-- Both collision integrals exist at every point before time one. -/
  collision : ∀ t ∈ Ico (0:ℝ) 1, ∀ x v,
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ∧
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)
  /-- Equation (1.1) in the material derivative form, also at time zero. -/
  equation : ∀ t ∈ Ico (0:ℝ) 1, ∀ y v,
    HasDerivWithinAt (fun s => f s (y + s • v) v)
      (collisionRhs k f t (y + t • v) v) (Ico 0 1) t
  /-- Finite mass, energy, spatial second moment and absolute entropy. -/
  integrals : ∀ t ∈ Ici (0:ℝ),
    let g := fun z : Vel × Vel => f t z.1 z.2
    Integrable g (volume.prod volume) ∧
    Integrable (fun z => ‖z.2‖ ^ 2 * g z) (volume.prod volume) ∧
    Integrable (fun z => ‖z.1‖ ^ 2 * g z) (volume.prod volume) ∧
    Integrable (fun z => g z * Real.log (g z)) (volume.prod volume)
  /-- Every nonnegative conservative mild competitor agrees almost everywhere,
  even without a prescribed jointly measurable representative. -/
  unique : ∀ g : Gas, ConservativeMildAEBefore k d g →
    (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2)
      =ᵐ[(volume.restrict (Ico 0 1)).prod (volume.prod volume)]
        (fun p => g p.1 p.2.1 p.2.2)
  /-- Both one-sided limits at the origin in (1.3). -/
  breakdown : PointwiseBreakdown k f
  /-- Unboundedness of the indicated spatial derivative at zero velocity. -/
  spatial : SpatialBreakdown k f

/-- Theorem 1, with an explicit universal threshold for the amplitude. -/
def FocusingStatement : Prop :=
  0 < SmallData.threshold ∧ ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ SmallData.threshold →
    InitialRegularity k d ∧ ∃ f, FocusingSolution k d f

/-- Joint statement of Theorem 1 and Remark 2, with a single witness
for the local and global obstructions at every Sobolev order. -/
def FocusingWithSobolevLoss : Prop :=
  0 < SmallData.threshold ∧ ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ SmallData.threshold →
    InitialRegularity k d ∧ ∃ f, FocusingSolution k d f ∧
      SpatialSobolevBreakdown k f ∧ (k.γ = 0 → HolderBreakdown f)

end BoltzmannBlowup
