module

public import BoltzmannBlowup.Fluid.Hydro.Scale
public import BoltzmannBlowup.Fluid.Profile
public import BoltzmannBlowup.Fluid.Moments.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Statement of the fluid theorem

Theorem 1 of the fluid manuscript (`th:main`, `eq:BE`,
`eq:match`), including the independent choice of the hydrodynamic
trajectory and the prescribed profile in Remark 2. We use a common
strictly decreasing sequence of Knudsen numbers for the three families.
The derivative in the equation is along a free characteristic, with
a one-sided derivative at time zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- Smooth initial data with three bounded derivatives and rapid decrease
of all velocity and spatial derivatives locally in space. -/
structure Initial (F : Gas) : Prop where
  /-- Strict positivity everywhere. -/
  positive : ∀ x v, 0 < F 0 x v
  /-- Smoothness in both phase variables. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry (F 0))
  /-- Uniform bounds through order three. -/
  bounded : ∀ m : ℕ, m ≤ 3 → ∃ C : ℝ, ∀ z,
    ‖iteratedFDeriv ℝ m (Function.uncurry (F 0)) z‖ ≤ C
  /-- Local Schwartz estimates in velocity. -/
  rapid : ∀ m k : ℕ, ∀ R : ℝ, ∃ C : ℝ, ∀ x v : Vel, ‖x‖ ≤ R →
    bracket v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (F 0)) (x,v)‖ ≤ C

/-- Pointwise solution of the scaled equation before time T. -/
structure ClassicalSolution (ε T : ℝ) (F : Gas) : Prop where
  /-- Global pointwise upper bound on the slab. -/
  bounded : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x v, F t x v ≤ C
  /-- Strict positivity. -/
  positive : ∀ t ∈ Ico 0 T, ∀ x v, 0 < F t x v
  /-- Continuous differentiability up to the initial time. -/
  joint : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ)
  /-- Smooth spatial and velocity slices. -/
  smooth : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- Pointwise existence of the two collision terms and the velocity moment. -/
  collision : ∀ t ∈ Ico 0 T, ∀ x,
    Integrable (F t x) ∧ Integrable (fun v => F t x v • v) ∧
      ∀ v, Integrable (QplusTerm (F t x) (F t x) v) collisionMeasure
  /-- The material derivative in the scaled Boltzmann equation. -/
  equation : ∀ t ∈ Ico 0 T, ∀ y v,
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      ((ε^2)⁻¹ * Q (F t (freeX ε t y v)) (F t (freeX ε t y v)) v) (Ico 0 T) t

/-- Smooth solution up to a time strictly greater than the prescribed focus. -/
def SmoothThrough (ε T : ℝ) (F : Gas) : Prop :=
  ∃ U > T, ClassicalSolution ε U F ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 U ×ˢ univ)

/-- Local continuation across the singular time, with a density bound integrable in time. -/
def Continued (ε T : ℝ) (F : Gas) : Prop :=
  ∃ U > T, Moments.Trace ε U F ∧
    (∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v) ∧
    ∃ k : ℝ → ℝ, IntegrableOn k (Icc 0 U) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ x, Integrable (F t x) ∧ rho F t x ≤ k t

/-- Conditions common to the singular families and the smooth comparison
solutions, including both limits of part (i) and the uniform convergence of part (ii). -/
structure PreparedFamily (ε : ℕ → ℝ) (T : ℝ) (u : Field) (F : ℕ → Gas) : Prop where
  /-- Data for each Knudsen number. -/
  initial : ∀ n, Initial (F n)
  /-- Exact positive classical equations before T. -/
  solution : ∀ n, ClassicalSolution (ε n) T (F n)
  /-- Mild strong trace and relative entropy identity on the closed interval. -/
  trace : ∀ n, Moments.Trace (ε n) T (F n)
  /-- Finiteness of the reference energy. -/
  energy : Integrable (fun x => ‖u 0 x‖^2)
  /-- Energy-matched relative entropy. -/
  entropy_limit : Tendsto (fun n => ((ε n)^2)⁻¹ * entropy (F n 0))
    atTop (𝓝 ((∫ x, ‖u 0 x‖^2) / 2))
  /-- Integrability of the scaled initial discrepancy with two velocity moments. -/
  integrable : ∀ n, Integrable (phaseWeight 2 (Regular.initialError (ε n) u (F n)))
    (volume.prod volume)
  /-- Weighted L¹ preparation. -/
  preparation : Tendsto (fun n => phaseNorm 2 (Regular.initialError (ε n) u (F n)))
    atTop (𝓝 0)
  /-- Uniform convergence on the entire space before any earlier time. -/
  convergence : ∀ S < T, ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S, ∀ x,
    |rho (F n) t x - 1| ≤ η ∧ ‖current (ε n) (F n) t x - u t x‖ ≤ η

/-- Part (iii), at an individual Knudsen number. -/
structure Matches (ε T : ℝ) (u : Field) (F : Gas) : Prop where
  /-- Finite norms for the actual unprojected current. -/
  mem : ∀ t ∈ Ico 0 T, MemX (current ε F t)
  /-- Convergence to the prescribed profile in X after rescaling. -/
  limit : Tendsto (fun t => xNorm (rescale (ell T t) (current ε F t - u t))) (𝓝[<] T) (𝓝 0)
  /-- The two-sided power law in the original variables. -/
  rate : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t) ^ (-(1:ℝ)/4) ≤ gradNorm (current ε F t) ∧
      gradNorm (current ε F t) ≤ C * (T-t) ^ (-(1:ℝ)/4)

/-- The velocity obtained by dividing the full current by density. -/
def bulk (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) : Vel := (rho F t x)⁻¹ • current ε F t x

/-- Finiteness and convergence in the inhomogeneous H¹ norm on each ball.
For smooth fields we use the L² norm of the field and of its three spatial columns. -/
def LocalH1 (T : ℝ) (w : Field) : Prop :=
  ∀ R > (0:ℝ), let μ := volume.restrict (Metric.ball (0:Vel) R)
    (∀ t ∈ Ico 0 T, ContDiff ℝ 1 (w t) ∧ MemLp (w t) 2 μ ∧
      ∀ i, MemLp (spatialDerivative i (w t)) 2 μ) ∧
    Tendsto (fun t => (eLpNorm (w t) 2 μ).toReal) (𝓝[<] T) (𝓝 0) ∧
    ∀ i, Tendsto (fun t => (eLpNorm (spatialDerivative i (w t)) 2 μ).toReal)
      (𝓝[<] T) (𝓝 0)

/-- Spatial breakdown in every neighbourhood, detected along the first coordinate axis. -/
def AxisUnbounded (m : ℕ) (T : ℝ) (F : Gas) : Prop :=
  ∀ η > (0:ℝ), ∀ M : ℝ, ∃ t ∈ Ioo (T-η) T, 0 < t ∧
    ∃ r : ℝ, |r| < η ∧ M < |iteratedDeriv m (fun s => F t (s • axis 0) 0) r|

/-- At every sufficiently small dyadic radius, a second derivative
grows at least as fast as in Remark 3. The time is one of the two
endpoints of the window in (6.3). -/
def SecondDerivativeRate (T : ℝ) (F : Gas) : Prop :=
  ∀ᶠ n : ℕ in atTop, let r := ((2:ℝ)^n)⁻¹
    let s := r^((371:ℝ)/192)
    ∃ t ∈ Ioo 0 T, (T-t = s ∨ T-t = s/2) ∧ ∃ x : ℝ, |x| ≤ r ∧
      r^(-(23:ℝ)/384) ≤ |iteratedDeriv 2 (fun y => F t (y • axis 0) 0) x|

/-- The bounded-density option of (iv), including the extra derivative estimate of Remark 3. -/
structure BoundedDensity (ε T : ℝ) (u : Field) (F : Gas) : Prop where
  /-- Uniform bound on the density up to T. -/
  bound : ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, rho F t x ≤ C
  /-- Local uniform convergence of the rescaled density. -/
  limit : ∀ R > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x : Vel, ‖x‖ ≤ R →
    |rho F t (ell T t • x) - 1| ≤ η
  /-- Convergence of the intrinsic velocity on every bounded ball. -/
  quotient : LocalH1 T (fun t => rescale (ell T t) (bulk ε F t - u t))
  /-- Unbounded third derivative. -/
  third : AxisUnbounded 3 T F
  /-- Lower bound for the second derivative at all sufficiently small dyadic radii. -/
  second : SecondDerivativeRate T F
  /-- The density at the focus is finite and has been normalised to one. -/
  focus : (∀ t ∈ Icc 0 T, ∀ x, Integrable (F t x)) ∧
    ContinuousOn (Function.uncurry (rho F)) (Icc 0 T ×ˢ univ) ∧ rho F T 0 = 1

/-- The concentrating-density option of (iv). -/
def Concentrates (T : ℝ) (F : Gas) : Prop :=
  Tendsto (fun t => rho F t 0) (𝓝[<] T) atTop ∧
    Tendsto (fun t => deriv (fun s => F s 0 0) t) (𝓝[<] T) atBot

/-- The three solution families with one common sequence of Knudsen numbers. -/
def FluidConclusion (T : ℝ) (u w : Field) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ bounded : Bool, ∃ F : ℕ → Gas, PreparedFamily ε T u F ∧
      ∀ n, Matches (ε n) T w (F n) ∧ Continued (ε n) T (F n) ∧
        if bounded then BoundedDensity (ε n) T w (F n) else Concentrates T (F n)) ∧
    ∃ G : ℕ → Gas, PreparedFamily ε T u G ∧ ∀ n, SmoothThrough (ε n) T (G n)

/-- Theorem 1, with the same velocity in the fluid limit and the singular profile. -/
def FluidStatement : Prop := ∀ T : ℝ, 0 < T → ∀ u : Field, NS T u → Profile T u →
  FluidConclusion T u u

end BoltzmannBlowup.Fluid
