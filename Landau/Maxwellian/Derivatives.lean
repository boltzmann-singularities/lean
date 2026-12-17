module

public import Landau.Maxwellian.Example
public import Landau.Conservation.Coordinates

/-!
# Exact velocity derivatives of the local Maxwellian

Section 1.1, the collision side of (1.1) (`eq:Landau`). The first and
second velocity derivatives are the Gaussian multiplied by a polynomial
of degree one and two, respectively. The normalized Hessian is a
constant diagonal matrix plus an outer product.
-/

@[expose] public section
noncomputable section

open Real
open scoped ContDiff

namespace Landau.Maxwellian

open Conservation

/-- Logarithmic velocity derivative in the i-th coordinate. -/
def slope (s : ℝ) (x : Vel) (i : Fin 3) (v : Vel) : ℝ :=
  -2 * s * (x + s • v) i

/-- Hessian divided by the Gaussian itself. -/
def curvature (s : ℝ) (x : Vel) (i j : Fin 3) (v : Vel) : ℝ :=
  4 * s ^ 2 * ((x + s • v) i * (x + s • v) j) -
    (if j = i then 2 * s ^ 2 else 0)

/-- Smoothness as a function of velocity. -/
theorem smooth_slice (s : ℝ) (x : Vel) : ContDiff ℝ ∞ (slice s x) := by
  have h : ContDiff ℝ ∞ (fun v : Vel => x + s • v) := by fun_prop
  exact (h.norm_sq (𝕜 := ℝ)).neg.exp

private theorem comp_shear {s : ℝ} {x v : Vel} {i : Fin 3} {f : Vel → ℝ} {a : ℝ}
    (h : HasPartial i (x + s • v) f a) :
    HasPartial i v (fun w => f (x + s • w)) (a * s) := by
  have ht : HasDerivAt (fun t : ℝ => s * t) s 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s
  unfold HasPartial at *
  have hc : HasDerivAt (fun t : ℝ => f (x + s • v + t • basisVec i)) a (s * 0) := by
    simpa only [mul_zero] using h
  simpa only [Function.comp_def, smul_add, smul_smul, add_assoc] using hc.comp 0 ht

private theorem hasPartial_slice (s : ℝ) (x v : Vel) (i : Fin 3) :
    HasPartial i v (slice s x) (slope s x i v * slice s x v) := by
  let y := x + s • v
  have he : HasPartial i y (fun u => exp (-‖u‖ ^ 2)) (exp (-‖y‖ ^ 2) * -(2 * y i)) := by
    have h := hasPartial_norm_sq i y
    unfold HasPartial at *
    simpa only [Pi.neg_apply, zero_smul, add_zero] using h.neg.exp
  refine (comp_shear he).congr ?_
  unfold slope slice
  dsimp only [y]
  ring

/-- Exact first derivative of the local Maxwellian. -/
theorem first_eq (s : ℝ) (x v : Vel) (i : Fin 3) :
    first (slice s x) i v = slope s x i v * slice s x v :=
  HasDerivAt.unique (hasPartial_first (smooth_slice s x) i v) (hasPartial_slice s x v i)

/-- Exact velocity Hessian of the local Maxwellian. -/
theorem second_eq (s : ℝ) (x v : Vel) (i j : Fin 3) :
    second (slice s x) i j v = curvature s x i j v * slice s x v := by
  have hd := hasPartial_second (smooth_slice s x) i j v
  have he : first (slice s x) j = fun w => slope s x j w * slice s x w :=
    funext fun w => first_eq s x w j
  rw [he] at hd
  have hs := (comp_shear (hasPartial_coord i j (x + s • v))).const_mul (-2 * s)
  refine (HasDerivAt.unique hd (hs.mul (hasPartial_slice s x v i))).trans ?_
  unfold slope curvature
  split <;> ring

end Landau.Maxwellian
