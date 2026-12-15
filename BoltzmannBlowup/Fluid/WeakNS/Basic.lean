module

public import BoltzmannBlowup.Fluid.Pressure.Main

/-!
# Distributional Navier–Stokes equations for the regular velocity input

For `eq:NS` in §1, use only the velocity path, its initial compact
support and the two conservation laws on the open spacetime domain.
All derivatives in the equations act on the test functions. Vanishing
divergence of the vector test field removes the pressure. Tests can
depend jointly on space and time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open Pressure

namespace WeakNS

/-- A vector field on a single spatial slice, indexed by component. -/
abbrev Vector := Idx → Vel → ℝ

/-- A smooth scalar test compactly supported in the open time slab. -/
structure Interior (S : ℝ) (φ : Scalar) : Prop where
  /-- Joint smoothness. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry φ)
  /-- Joint compact support. -/
  compact : HasCompactSupport (Function.uncurry φ)
  /-- The support avoids the two time endpoints. -/
  inside : tsupport (Function.uncurry φ) ⊆ Ioo 0 S ×ˢ univ

/-- Spatial pairing on one time slice. -/
def pairing (v W : Vector) : ℝ := ∑ i, pair (v i) (W i)

/-- Components of the velocity at one time. -/
def value (u : Field) (t : ℝ) : Vector := fun i => component u i t

/-- Convection and diffusion with both derivatives of the Laplacian
and the derivative of the tensor divergence on the spatial test. -/
def action (ν : ℝ) (v W : Vector) : ℝ :=
  ∑ i, (ν * pair (v i) (lap (W i)) + ∑ j, pair (v i * v j) (D j (W i)))

/-- Orthogonality to pressure gradients. -/
def Solenoidal (W : Vector) : Prop := ∑ i, D i (W i) = 0

/-- The distributional identities inside the slab. Integration across
the closed interval gives the same tests because the supports are
strictly interior. -/
structure Laws (ν S : ℝ) (u : Field) : Prop where
  /-- Distributional incompressibility. -/
  divergence : ∀ φ, Interior S φ →
    (∫ t in Icc 0 S, pairing (value u t) (fun i => D i (φ t))) = 0
  /-- Momentum balance against every smooth compactly supported
  divergence-free spacetime vector test. -/
  momentum : ∀ W : Idx → Scalar, (∀ i, Interior S (W i)) →
    (∀ t, Solenoidal (fun i => W i t)) →
    (∫ t in Icc 0 S, pairing (value u t) (fun i => dt (W i) t) +
      action ν (value u t) (fun i => W i t)) = 0

end WeakNS

/-- The velocity-only formulation of `eq:NS`. The path is continuous
in all spatial Sobolev orders up to every time below T, represented by
smooth spatial slices. The equations hold as distributions on the open
slabs. Neither a pressure nor a time derivative is part of the input. -/
structure DistributionalFlow (ν T : ℝ) (u : Field) : Prop where
  /-- Time continuity in all spatial Sobolev orders. -/
  velocity : ∀ S ∈ Ioo 0 T, ∀ i, SobolevSlab S (component u i)
  /-- Compact support of the initial velocity. -/
  compact : HasCompactSupport (u 0)
  /-- Distributional equations on the open spacetime domain. -/
  laws : ∀ S ∈ Ioo 0 T, WeakNS.Laws ν S u

end BoltzmannBlowup.Fluid
