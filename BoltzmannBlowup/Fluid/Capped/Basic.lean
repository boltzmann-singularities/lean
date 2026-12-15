module

public import BoltzmannBlowup.Fluid.Moments.Basic
public import BoltzmannBlowup.Fluid.Mild.Transport

/-!
# The density-capped approximation of the Boltzmann equation

For the global continuation in Remark 4 (`sec:conclude`), the approximate
collision term of `eq:BE` is divided by $1+ρ/n$. At each fixed positive
cap, the solution is constructed on the entire positive time axis.
Velocity and phase bounds on a finite interval may depend on the cap
and interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

/-- Reciprocal factor in the capped collision operator. -/
def factor (n r : ℝ) := (1 + r / n)⁻¹

/-- Signed source of the approximate equation in material coordinates. -/
def source (ε n : ℝ) (F : Gas) : Gas := fun t x v =>
  (ε ^ 2)⁻¹ * factor n (rho F t x) * Q (F t x) (F t x) v

/-- Spatial localisation of the deviation from equilibrium. -/
def Spatial (f : Vel → Vel → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x v,
  |f x v - M v| ≤ C * bracket x ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ))

/-- Continuous strictly positive approximate initial data. -/
structure Data (f : Vel → Vel → ℝ) : Prop where
  /-- Continuity in phase space. -/
  continuous : Continuous (Function.uncurry f)
  /-- Velocity decay with twelve inverse powers. -/
  upper : ∃ B : ℝ, 0 < B ∧ ∀ x v, f x v ≤ B * bracket v ^ (-(12:ℝ))
  /-- A positive multiple of the equilibrium below the datum. -/
  lower : ∃ c : ℝ, 0 < c ∧ ∀ x v, c * M v ≤ f x v

/-- Global mild and characteristic solution of the capped problem. -/
structure Solution (ε n : ℝ) (f : Vel → Vel → ℝ) (F : Gas) : Prop where
  /-- Positive Knudsen number. -/
  knudsen : 0 < ε
  /-- Positive density cap. -/
  cap : 0 < n
  /-- Initial regularity and bounds. -/
  data : Data f
  /-- The initial condition is attained pointwise. -/
  initial : F 0 = f
  /-- Continuity on phase space for all nonnegative times. -/
  joint : Mild.Joint (Ici 0) F
  /-- Strict positivity on every trajectory. -/
  positive : ∀ t ≥ 0, ∀ x v, 0 < F t x v
  /-- Uniform polynomial decay on each finite slab. -/
  upper : ∀ U ≥ 0, ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 U, ∀ x v, F t x v ≤ B * bracket v ^ (-(12:ℝ))
  /-- Uniform lower Maxwellian on each finite slab. -/
  lower : ∀ U ≥ 0, ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 U, ∀ x v, c * M v ≤ F t x v
  /-- Continuity of the collision response. -/
  source_joint : Mild.Joint (Ici 0) (source ε n F)
  /-- Classical derivative along every characteristic. -/
  flow : ∀ t ≥ 0, ∀ y v, HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      (source ε n F t (freeX ε t y v) v) (Ici 0) t
  /-- Signed mild equation along each characteristic. -/
  mild : ∀ t ≥ 0, ∀ y v,
    F t (freeX ε t y v) v = f y v + ∫ s in Icc 0 t, source ε n F s (freeX ε s y v) v
  /-- Propagation of the integrated second moment of the deviation. -/
  moment : Integrable (phaseWeight 2 (f - Moments.equilibrium)) (volume.prod volume) →
    ∀ U ≥ 0, ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 U, Moments.Bound 2 (F t - Moments.equilibrium) D
  /-- Propagation of spatial localisation when available initially. -/
  spatial : Spatial f → ∀ U ≥ 0, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 U, ∀ x v,
    |F t x v - M v| ≤ C * bracket x ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ))

end BoltzmannBlowup.Fluid.Capped
