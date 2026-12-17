module

public import Landau.Singularity.Symmetry
public import Landau.Singularity.TraceSubstitution
public import Landau.Data.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Velocity curvature of the incoming profile

This identifies the number −B′(1) in `eq:curv`. The incoming velocity
slice through zero is B of the bracket. Along a unit vector the bracket
has first derivative zero and second derivative one at the origin.
-/

@[expose] public section
noncomputable section

open Real
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

/-- A two-letter differentiating word. -/
def pairWord (d e : Direction) : Word 2 := ![d, e]

/-- Number of spatial derivatives in the pair. -/
@[simp] theorem count_pair (d e : Direction) :
    wCount (pairWord d e) = cost d + cost e := by
  simp [pairWord, wCount_eq_sum, Fin.sum_univ_two]

/-- The second order word is a Hessian in the two prescribed directions. -/
theorem mixed_pair (d e : Direction) (s : ℝ) (F : Phase → ℝ) (q : Phase) :
    mixed (pairWord d e) s F q = fderiv ℝ (fderiv ℝ F) q (dir s d) (dir s e) := by
  simp [mixed, pairWord, iteratedFDeriv_two_apply]

/-- Word differentiating twice in the moving velocity coordinates. -/
def zz (i j : Fin 3) : Word 2 := pairWord (false, i) (false, j)

/-- Word differentiating twice in the space coordinates. -/
def xx (i j : Fin 3) : Word 2 := pairWord (true, i) (true, j)

/-- Velocity words contain no spatial directions. -/
@[simp] theorem count_zz (i j : Fin 3) : wCount (zz i j) = 0 := by simp [zz, cost]

/-- Second spatial words contain two spatial directions. -/
@[simp] theorem count_xx (i j : Fin 3) : wCount (xx i j) = 2 := by simp [xx, cost]

/-- Pure velocity second derivatives, in phase coordinates. -/
theorem mixed_zz (i j : Fin 3) (F : Phase → ℝ) (q : Phase) :
    mixed (zz i j) 1 F q = fderiv ℝ (fderiv ℝ F) q (0, basisVec i) (0, basisVec j) := by
  simp [zz, mixed_pair, dir]

/-- Pure spatial second derivatives, in phase coordinates. -/
theorem mixed_xx (i j : Fin 3) (F : Phase → ℝ) (q : Phase) :
    mixed (xx i j) 1 F q = fderiv ℝ (fderiv ℝ F) q (basisVec i, 0) (basisVec j, 0) := by
  simp [xx, mixed_pair, dir]

/-- The amplitude is smooth away from zero. -/
theorem smooth_B_at {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ B r := by
  have hL : ContDiffAt ℝ ∞ L r :=
    ((contDiffAt_const (c := exp 1)).add contDiffAt_id).log
      (by simpa using (add_pos (exp_pos 1) hr).ne')
  have hl := L_pos hr.le
  exact contDiffAt_const.div ((contDiffAt_id.pow 2).mul
    (hL.rpow_const_of_ne (p := 3 / 4) hl.ne')) (by change r ^ 2 * L r ^ (3 / 4 : ℝ) ≠ 0; positivity)

/-- The sign in `eq:curv` is strict, already for the initial profile. -/
theorem deriv_B_neg {r : ℝ} (hr : 0 < r) : deriv B r < 0 := by
  have hl := L_pos hr.le
  have he := add_pos (exp_pos 1) hr
  have hL : HasDerivAt L (1 / (exp 1 + r)) r :=
    ((hasDerivAt_id' r).const_add (exp 1)).log he.ne'
  have h := ((hasDerivAt_id' r).fun_pow 2).fun_mul (hL.rpow_const (p := 3 / 4) (.inl hl.ne'))
  have hb : B = (fun r : ℝ => r ^ 2 * L r ^ (3 / 4 : ℝ))⁻¹ := by
    funext x
    simp [B]
  rw [hb, (h.inv (by positivity)).deriv]
  apply div_neg_of_neg_of_pos
  · apply neg_neg_of_pos
    positivity
  · positivity

/-- Derivative of the scalar bracket. -/
theorem R_hasDerivAt (r : ℝ) : HasDerivAt R (r / R r) r := by
  refine ((((hasDerivAt_id' r).fun_pow 2).const_add 1).sqrt (by positivity)).congr_deriv ?_
  unfold R
  norm_num
  ring

/-- Exact chain rule on the radial velocity slice. -/
theorem radial_B_deriv (r : ℝ) :
    deriv (fun x => B (R x)) r = deriv B (R r) * (r / R r) :=
  (((smooth_B_at (R_pos r)).differentiableAt (by simp)).hasDerivAt.comp r
    (R_hasDerivAt r)).deriv

/-- The second derivative of B of the bracket at zero. -/
theorem radial_B_second : deriv (deriv (fun x => B (R x))) 0 = deriv B 1 := by
  have hR := R_hasDerivAt 0
  have hB := ((smooth_B_at (R_pos 0)).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  have h := (hB.hasDerivAt.comp 0 hR).fun_mul ((hasDerivAt_id' 0).fun_div hR (R_pos 0).ne')
  simp only [Function.comp_apply] at h
  rw [funext radial_B_deriv, h.deriv]
  simp

/-- The spatial profile is smooth at every point of phase space. -/
theorem smooth_initial : ContDiff ℝ ∞ initial := P_contDiff.of_le (by simp)

/-- Exact value of each diagonal velocity derivative of P at the focus. -/
theorem initial_zz (i : Fin 3) : mixed (zz i i) 1 initial 0 = deriv B 1 := by
  have h : (fun x : ℝ => initial (0, x • basisVec i)) = (fun x => B (R x)) := by
    funext x
    simp [initial, bracket, R, norm_smul]
  have hd := ray_second (vel_smooth smooth_initial) (basisVec i) 0
  rw [h, radial_B_second, zero_smul, vel_hessian smooth_initial] at hd
  rw [mixed_zz]
  exact hd.symm

end Landau.Singularity
