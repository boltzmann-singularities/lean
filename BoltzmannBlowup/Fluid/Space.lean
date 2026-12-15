module

public import BoltzmannBlowup.Fluid.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The norm of the prescribed current

In (H) (`eq:profile`) and `eq:match`, the homogeneous first-order Sobolev
norm is taken together with the L⁶ norm. For smooth representatives we
use the sum of the three L² column norms of the derivative. All convergence
statements require finiteness of the norms, separately from their values.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace BoltzmannBlowup.Fluid

/-- A column of the spatial derivative of a vector field. -/
def spatialDerivative (i : Fin 3) (u : Vel → Vel) (x : Vel) : Vel :=
  fderiv ℝ u x (axis i)

/-- Divergence-free spatial slice. -/
def solenoidal (u : Vel → Vel) : Prop :=
  ∀ x, ∑ i : Fin 3, spatialDerivative i u x i = 0

/-- Smooth representative in the space X of the fluid manuscript. -/
def MemX (u : Vel → Vel) : Prop :=
  ContDiff ℝ ∞ u ∧ MemLp u 6 volume ∧ ∀ i, MemLp (spatialDerivative i u) 2 volume

/-- Sum of the L² norms of the spatial derivatives. -/
def gradNorm (u : Vel → Vel) : ℝ :=
  ∑ i : Fin 3, (eLpNorm (spatialDerivative i u) 2 volume).toReal

/-- The sum norm of the space X in (H). -/
def xNorm (u : Vel → Vel) : ℝ :=
  (eLpNorm u 6 volume).toReal + ∑ i : Fin 3, (eLpNorm (spatialDerivative i u) 2 volume).toReal

/-- Rescaling of a single spatial slice by r. -/
def rescale (r : ℝ) (u : Vel → Vel) (x : Vel) : Vel := r • u (r • x)

/-- The family of time-dependent profiles in (H). -/
def profilePath (T : ℝ) (u : Field) (r s : ℝ) : Vel → Vel :=
  rescale r (u (T - r^2*s))

end BoltzmannBlowup.Fluid
