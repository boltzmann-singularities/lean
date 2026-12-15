module

public import BoltzmannBlowup.Fluid.Expansion.Flight
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The jet of a smooth fluid trajectory

For §2 (`sec:regular`, `eq:NS`) the component equations determine all
pointwise compatibility conditions of the expansion. In particular,
`sample_compatible` uses the derivative of incompressibility, obtained
by differentiating a finite sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

/-- Sample the spatial and temporal derivatives of the trajectory and
the static thermal cutoff at one space-time point. -/
def sample (S : ℝ) (U : Field) (p : ℝ → Vel → ℝ) (ψ : Vel → ℝ)
    (a t : ℝ) (x : Vel) : Jet where
  u := U t x
  p := p t x
  theta := a * ψ x
  du i j := xDeriv [j] (component U i t) x
  ddu i j k := xDeriv [k,j] (component U i t) x
  dp i := xDeriv [i] (p t) x
  dTheta i := a * xDeriv [i] ψ x
  ddTheta i j := a * xDeriv [j,i] ψ x
  uTime i := hydroTime S (component U i) t x
  duTime i j := xDeriv [j] (hydroTime S (component U i) t) x
  pTime := hydroTime S p t x

/-- The error comparison profile at time `t` and position `x`. -/
def expansion (ε S : ℝ) (U : Field) (p : ℝ → Vel → ℝ) (ψ : Vel → ℝ)
    (a : ℝ) : Gas := fun t x => (sample S U p ψ a t x).profile ε

private theorem coordinate_symm {f : Vel → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Idx) (x : Vel) : xDeriv [i,j] f x = xDeriv [j,i] f x := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  simp only [xDeriv]
  rw [fderiv_clm_apply h (differentiableAt_const (axis j)),
    fderiv_clm_apply h (differentiableAt_const (axis i))]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    (hasFDerivAt_const _ _).fderiv, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs _ _

/-- Differentiating incompressibility term by term. -/
theorem differentiated_divergence {S : ℝ} {U : Field} {p : ℝ → Vel → ℝ}
    (h : HydroSolution S U p) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) (k : Idx) :
    ∑ i : Idx, xDeriv [k,i] (component U i t) x = 0 := by
  let A (i : Idx) := xDeriv [i] (component U i t)
  have h₀ : (fun y => ∑ i : Idx, A i y) = fun _ => (0 : ℝ) :=
    funext (h.div t ht)
  have hd (i : Idx) : DifferentiableAt ℝ (A i) x :=
    (smooth_xDeriv ((h.velocity i).smooth t ht) [i]).differentiable (by simp) x
  have he := congrArg (fun f : Vel → ℝ => fderiv ℝ f x (axis k)) h₀
  rw [fderiv_fun_sum (fun i _ => hd i), sum_apply, (hasFDerivAt_const _ _).fderiv] at he
  exact he

/-- A classical fluid trajectory provides a compatible jet at each point. -/
theorem sample_compatible {S : ℝ} {U : Field} {p : ℝ → Vel → ℝ}
    (h : HydroSolution S U p) (ψ : Vel → ℝ) (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S)
    (x : Vel) : (sample S U p ψ a t x).Compatible where
  div := h.div t ht x
  dDiv := differentiated_divergence h ht x
  symm i j k := coordinate_symm ((h.velocity i).smooth t ht) k j x
  momentum := h.momentum t ht x

end BoltzmannBlowup.Fluid.Expansion
