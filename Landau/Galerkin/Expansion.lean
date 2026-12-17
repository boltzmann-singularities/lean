module

public import Landau.Galerkin.Basic
public import Landau.Joint.Differential

/-!
# Phase-coordinate expansion of the Galerkin operator

Section 3.1, the linear equation following (3.3) (`eq:delay`). The
rank-three expression using the columns of V agrees pointwise with the
contraction of the six-dimensional matrix VVᵀ against the Hessian.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace Landau.Galerkin

/-- Expand a bilinear form on a repeated argument into the fixed phase
basis. No symmetry is needed. -/
theorem bilinear_eq (A : Phase →L[ℝ] Phase →L[ℝ] ℝ) (z : Phase) :
    A z z = ∑ i, ∑ j, phaseCoord z i * phaseCoord z j * A (dir 1 i) (dir 1 j) := by
  calc
    _ = A (∑ i, phaseCoord z i • dir 1 i) (∑ j, phaseCoord z j • dir 1 j) := by
      rw [sum_phaseCoord_smul_dir]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]

/-- Contraction with the coefficient matrix in the unscaled coordinate basis. -/
theorem op_eq (V : Fin 3 → Phase → Phase) (u : Phase → ℝ) (x : Phase) :
    op V u x =
      ∑ i, ∑ j, coeff V i j x * fderiv ℝ (fderiv ℝ u) x (dir 1 i) (dir 1 j) := by
  simp only [op, Linear.diffusion, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, bilinear_eq (fderiv ℝ (fderiv ℝ u) x), coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Smoothness of the coefficients for a smooth column family. -/
theorem coeff_smooth {V : Fin 3 → Phase → Phase} (hV : ∀ l, ContDiff ℝ ∞ (V l))
    (i j : Direction) : ContDiff ℝ ∞ (coeff V i j) := by
  unfold coeff
  simp_rw [← Joint.coordinate_apply]
  exact ContDiff.sum fun l _ => ((Joint.coordinate i).contDiff.comp (hV l)).mul
    ((Joint.coordinate j).contDiff.comp (hV l))

/-- The frozen operator preserves spatial smoothness. -/
theorem op_smooth {V : Fin 3 → Phase → Phase} {u : Phase → ℝ}
    (hV : ∀ l, ContDiff ℝ ∞ (V l)) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (op V u) := by
  have he : op V u = fun x =>
      ∑ i, ∑ j, coeff V i j x * fderiv ℝ (fderiv ℝ u) x (dir 1 i) (dir 1 j) :=
    funext (op_eq V u)
  have hd := (hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  rw [he]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (coeff_smooth hV i j).mul ((hd.clm_apply contDiff_const).clm_apply contDiff_const)

end Landau.Galerkin
