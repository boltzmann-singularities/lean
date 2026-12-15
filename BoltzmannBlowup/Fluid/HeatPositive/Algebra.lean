module

public import BoltzmannBlowup.Fluid.HeatPositive.Row

/-!
# Quadratic polynomials on spatial rays

For the barriers in §2 (`sec:regular`, `eq:approx`) we differentiate
the squared distance to a moving center along coordinate directions.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Positive

open Regular

variable {f : ℝ → ℝ} {a b : ℝ}

/-- Constant multiples of the two derivatives. -/
theorem Row.scale (hf : Row f a b) (c : ℝ) :
    Row (fun s => c * f s) (c * a) (c * b) := by
  refine ⟨hf.diff.const_mul c,hf.first.const_mul c,?_⟩
  have he : deriv (fun s => c * f s) = fun s => c * deriv f s :=
    funext fun s => ((hf.diff s).hasDerivAt.const_mul c).deriv
  rw [he]
  exact hf.second.const_mul c

/-- Adding a constant does not affect the derivatives. -/
theorem Row.shift (hf : Row f a b) (c : ℝ) : Row (fun s => c + f s) a b := by
  refine ⟨(differentiable_const c).add hf.diff,hf.first.const_add c,?_⟩
  have he : deriv (fun s => c + f s) = deriv f :=
    funext fun s => ((hf.diff s).hasDerivAt.const_add c).deriv
  rw [he]
  exact hf.second

/-- Two derivatives for a function subtracted from a constant. -/
theorem Row.const_sub (hf : Row f a b) (c : ℝ) :
    Row (fun s => c - f s) (-a) (-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (hf.scale (-1)).shift c

/-- Derivatives of a square. -/
theorem Row.square (hf : Row f a b) :
    Row (fun s => f s ^ 2) (2 * f 0 * a) (2 * a ^ 2 + 2 * f 0 * b) := by
  have hd (s) : HasDerivAt (fun t => f t ^ 2) (2 * f s * deriv f s) s := by
    simpa using! (hf.diff s).hasDerivAt.pow 2
  refine ⟨fun s => (hd s).differentiableAt,?_,?_⟩
  · rw [← hf.first.deriv]
    exact hd 0
  · rw [funext (fun s => (hd s).deriv)]
    convert (hf.first.const_mul 2).mul hf.second using 1
    rw [hf.first.deriv]
    ring

/-- First two derivatives of squared distance to a fixed point. -/
theorem ray_sq (x y : Vel) (i : Fin 3) :
    Row (fun s => ‖ray x i s - y‖ ^ 2) (2 * (x - y) i) 2 := by
  have hd (s) : HasDerivAt (fun r => ‖ray x i r - y‖ ^ 2) (2 * ((x - y) i + s)) s := by
    have hx : ⟪ray x i s - y,axis i⟫ = (x - y) i + s := by
      simp [ray,axis,EuclideanSpace.inner_single_right]
      ring
    simpa only [hx] using ((ray_deriv x i s).sub_const y).norm_sq
  refine ⟨fun s => (hd s).differentiableAt,?_,?_⟩
  · simpa using hd 0
  · rw [funext (fun s => (hd s).deriv)]
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_add ((x-y) i)).const_mul 2)

/-- Coordinate sum used in the transport term. -/
theorem dot (x y : Vel) : (∑ i, y i * x i) = ⟪x,y⟫ := by
  simp only [PiLp.inner_apply,Real.inner_apply,mul_comm]

end BoltzmannBlowup.Fluid.Thermal.Positive
