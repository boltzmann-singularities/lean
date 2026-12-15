module

public import BoltzmannBlowup.Fluid.Space
public import BoltzmannBlowup.Fluid.Regular.Basic

/-!
# Smooth Navier–Stokes data on closed intervals

The classical component equations in `eq:NS` are specified for a positive
viscosity. This permits the time change from viscosity one to viscosity
two. In §2 (`sec:regular`) only closed intervals strictly before the
terminal time are used. The pressure is taken in the square-integrable
gauge. Spatial derivatives are indexed by words of coordinate directions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace BoltzmannBlowup.Fluid

open Regular

/-- Uniform spatial regularity for a scalar field on a finite time slab. -/
structure HydroRegular (S : ℝ) (f : ℝ → Vel → ℝ) : Prop where
  /-- Spatial smoothness including the two time endpoints. -/
  smooth : ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (f t)
  /-- Joint continuity of each spatial derivative. -/
  continuous : ∀ l, ContinuousOn (fun z : ℝ × Vel => xDeriv l (f z.1) z.2)
    (Icc 0 S ×ˢ univ)
  /-- The spatial Sobolev and supremum bounds on the slab. -/
  bounds : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S,
    (∀ x, |xDeriv l (f t) x| ≤ C) ∧
    Integrable (fun x => (xDeriv l (f t) x) ^ 2) ∧
    (∫ x, (xDeriv l (f t) x) ^ 2) ≤ C

/-- Time derivative of a scalar component, including one-sided derivatives. -/
def hydroTime (S : ℝ) (f : ℝ → Vel → ℝ) (t : ℝ) (x : Vel) : ℝ :=
  derivWithin (fun s => f s x) (Icc 0 S) t

/-- Regularity used for the time-dependent coefficients in the expansion. -/
structure HydroComponent (S : ℝ) (f : ℝ → Vel → ℝ) : Prop extends HydroRegular S f where
  /-- The first time derivative also has spatial regularity. -/
  time : HydroRegular S (hydroTime S f)
  /-- Time differentiation commutes with spatial differentiation. -/
  deriv : ∀ l, ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt
    (fun s => xDeriv l (f s) x) (xDeriv l (hydroTime S f t) x) (Icc 0 S) t

/-- Coordinate component of a time-dependent vector field. -/
def component (u : Field) (i : Fin 3) (t : ℝ) (x : Vel) : ℝ := u t x i

/-- The strong equations of `eq:NS` with viscosity ν. -/
structure NavierStokes (ν S : ℝ) (u : Field) (p : ℝ → Vel → ℝ) : Prop where
  /-- Velocity regularity. -/
  velocity : ∀ i, HydroComponent S (component u i)
  /-- Pressure regularity in the square-integrable gauge. -/
  pressure : HydroComponent S p
  /-- Compact support of the initial velocity. -/
  compact : HasCompactSupport (u 0)
  /-- Incompressibility. -/
  div : ∀ t ∈ Icc 0 S, ∀ x, ∑ i : Fin 3, xDeriv [i] (component u i t) x = 0
  /-- Momentum equation in each coordinate. -/
  momentum : ∀ t ∈ Icc 0 S, ∀ x i,
    hydroTime S (component u i) t x +
      (∑ j : Fin 3, u t x j * xDeriv [j] (component u i t) x) +
      xDeriv [i] (p t) x =
      ν * ∑ j : Fin 3, xDeriv [j,j] (component u i t) x

/-- The viscosity-two trajectory used in §2. -/
abbrev HydroSolution (T : ℝ) (u : Field) (p : ℝ → Vel → ℝ) : Prop :=
  NavierStokes 2 T u p

end BoltzmannBlowup.Fluid
