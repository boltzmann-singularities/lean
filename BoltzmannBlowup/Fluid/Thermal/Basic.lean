module

public import BoltzmannBlowup.Fluid.Hydro
public import BoltzmannBlowup.Fluid.Regular.Background
public import BoltzmannBlowup.Fluid.Energy.Basic
public import BoltzmannBlowup.Fluid.Expansion.Preparation

/-!
# The temperature equation and exact Maxwellian data

In §2 (`sec:regular`, `eq:approx`) a transported heat profile enters the
initial local Maxwellian. This formulation keeps the density, velocity and
temperature parameters separate. The main construction also works with
the alternative quadratic data in `Expansion.datum`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Thermal

open Regular Energy

/-- Passive scalar equation with thermal diffusivity three. -/
structure Heat (S : ℝ) (U : Field) (θ : ℝ → Vel → ℝ) : Prop extends HydroComponent S θ where
  /-- Pointwise equation, with one-sided time derivatives at the endpoints. -/
  equation : ∀ t ∈ Icc 0 S, ∀ x,
    hydroTime S θ t x + (∑ i : Fin 3, U t x i * xDeriv [i] (θ t) x) =
      3 * ∑ i : Fin 3, xDeriv [i,i] (θ t) x

/-- Initial temperature variation from §2. -/
structure Seed (ψ : Vel → ℝ) : Prop where
  /-- Smooth initial profile. -/
  smooth : ContDiff ℝ ∞ ψ
  /-- Compact support, independent of the parabolic time rescaling. -/
  compact : HasCompactSupport ψ
  /-- Nonnegative temperature variation. -/
  nonnegative : ∀ x, 0 ≤ ψ x
  /-- Nontriviality. -/
  nonzero : ∃ x, 0 < ψ x

/-- Local Maxwellian at density n, mean w and temperature τ. -/
def maxwell (n : ℝ) (w : Vel) (τ : ℝ) (v : Vel) : ℝ :=
  n * τ ^ (-(3:ℝ)/2) * M ((Real.sqrt τ)⁻¹ • (v - w))

/-- The exact prepared density at the initial time. -/
def initial (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) : Gas := fun a x =>
  maxwell (1 - ε * (a * ψ x)) (ε • u x) (1 + ε * (a * ψ x))

/-- Fluctuation associated with the exact density. -/
def datum (ε : ℝ) (u : Vel → Vel) (ψ : Vel → ℝ) : Gas := fun a x v =>
  (initial ε u ψ a x v - M v) / (ε * sqrtM v)

/-- Leading Gaussian mode, with the scalar evolving during the time slab. -/
def leading (U : Field) (θ : ℝ → Vel → ℝ) (a : ℝ) : Gas := fun t x v =>
  sqrtM v * Expansion.lead (U t x) (a * θ t x) v

/-- Smooth, rapidly decreasing fluctuation with strictly positive physical
density. The temperature may be below one. -/
structure PositiveData (ε : ℝ) (d : Gas) : Prop where
  /-- Continuity jointly with the parameter. -/
  cont : ContinuousOn (fun p : ℝ × Phase => d p.1 p.2.1 p.2.2) (parameters ε ×ˢ univ)
  /-- Smooth phase dependence. -/
  smooth : ∀ a ∈ parameters ε, ContDiff ℝ ∞ (Function.uncurry (d a))
  /-- Uniform decay of every derivative. -/
  decay : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ z : Phase,
    (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (d a)) z‖ ≤ C
  /-- Gaussian lower bound for the physical datum. -/
  lower : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ x v,
    c * Real.exp (-C * bracket v ^ 2) ≤ M v + ε * sqrtM v * d a x v

/-- Initial fluctuation error with spatial derivatives through order six. -/
def SmallInitial (D : ℝ) (d A : Vel → Vel → ℝ) : Prop :=
  ∀ l : List (Fin 3), l.length ≤ 6 →
    Integrable (jetSquare l (fun x v => d x v - A x v)) ∧
      (∫ z, jetSquare l (fun x v => d x v - A x v) z) ≤ D


/-- Approximate profile with a residual of the size required in (2.1). -/
def Corrected (ε S B V : ℝ) (U : Field) (θ : ℝ → Vel → ℝ) : Prop :=
  ∀ a ∈ parameters ε, ∃ A : Gas, Approximation ε S B V (V * ε^2) A ∧
    SmallInitial (V * ε^2) (A 0) (leading U θ a 0) ∧
    ∀ t ∈ Icc 0 S, ∀ x,
      Integrable (fun v => (A t x v - leading U θ a t x v)^2) ∧
      (∫ v, (A t x v - leading U θ a t x v)^2) ≤ V * ε^2

end Thermal

end BoltzmannBlowup.Fluid
