module

public import Landau.Conventions
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The singular laws of Theorem 1

Equations `eq:sing` and `eq:cusp`. The Hessian limit is stated as a
bilinear identity on arbitrary vectors. Taking the same unit vector in
both slots recovers the directional second derivative, and taking the
standard basis vectors recovers the entries of the matrix.
-/

@[expose] public section
noncomputable section

open Real Filter Topology
open scoped RealInnerProductSpace

namespace Landau

/-- The three sharp asymptotics for the pre-focusing density and its trace.
The same coefficient c appears in all three limits. -/
structure FocusingLaws (ε c : ℝ) (f : Gas) (trace : Phase → ℝ) : Prop where
  /-- The time derivative at the origin, normalized by the fourth root of log M. -/
  time : Tendsto (fun t => deriv (fun r => f r 0 0) t / log (M (1 - t)) ^ (1 / 4 : ℝ))
    (𝓝[<] 1) (𝓝 (-32 * π * c * ε ^ 2))
  /-- The full spatial Hessian at the origin, normalized by the square root of log M. -/
  space : ∀ e d : Vel, Tendsto (fun t =>
    fderiv ℝ (fderiv ℝ (fun x => f t x 0)) 0 e d / √(log (M (1 - t))))
      (𝓝[<] 1) (𝓝 (4 * k₀ * c * ε ^ 2 * ⟪e, d⟫))
  /-- The radial spatial derivative of the trace at zero velocity. -/
  cusp : ∀ e : Vel, ‖e‖ = 1 → Tendsto (fun h : ℝ =>
    fderiv ℝ (fun x => trace (x, 0)) (h • e) e / (h * √(log (1 / h))))
      (𝓝[>] 0) (𝓝 (4 * k₀ * c * ε ^ 2))

end Landau
