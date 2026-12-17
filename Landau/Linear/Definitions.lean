module

public import Landau.Conventions
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear problem on a time slab

In §3.1 of `sec:construction`, the increment in (3.3) (`eq:delay`)
satisfies a linear equation with zero initial value. The columns of V
give the three directions in `diffusion`. The directions are held fixed
when evaluating the Hessian. In particular no drift from differentiating
the columns is included.

`SpatiallySmooth` expresses the regularity used on each slab, including
continuity of spatial derivatives in both variables up to the endpoints.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Landau.Linear

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smoothness in space with jointly continuous spatial derivatives
on the closed time interval `[a,b]`. -/
structure SpatiallySmooth (a b : ℝ) (f : ℝ → E → Y) : Prop where
  /-- Smooth spatial slices, including at each endpoint. -/
  smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)
  /-- Joint continuity of derivatives of every spatial order. -/
  joint : ∀ k : ℕ, ContinuousOn
    (fun p : ℝ × E => iteratedFDeriv ℝ k (f p.1) p.2) (Icc a b ×ˢ univ)

/-- The contraction of the spatial Hessian with `V Vᵀ` in §3.1. -/
def diffusion (V : Fin 3 → E) (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, iteratedFDeriv ℝ 2 u x ![V i, V i]

end Landau.Linear
