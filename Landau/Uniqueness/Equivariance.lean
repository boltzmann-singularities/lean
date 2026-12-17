module

public import Landau.Uniqueness.Rotation

/-!
# Orthogonal equivariance of the full collision operator

The velocity Hessian transforms by the same change of basis as the
matrix of the density. Contracting the two tensors cancels the rotation,
so the rotated solution satisfies the same characteristic equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Landau

namespace Uniqueness

/-- Coordinate expansion in the velocity basis. -/
theorem basis_sum (v : Vel) : ∑ i, v i • basisVec i = v := by
  simpa [basisVec] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

/-- Coordinates of a bilinear differential. -/
theorem bilinear_sum (B : Vel →L[ℝ] Vel →L[ℝ] ℝ) (x y : Vel) :
    B x y = ∑ i, ∑ j, x i * y j * B (basisVec i) (basisVec j) := by
  calc
    _ = B (∑ i, x i • basisVec i) (∑ j, y j • basisVec j) := by rw [basis_sum, basis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc, mul_left_comm]

private theorem commute_pairs (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using Finset.sum_comm
    (s := Finset.univ) (t := Finset.univ)
    (f := fun p q : Fin 3 × Fin 3 => f p.1 p.2 q.1 q.2)

variable (R : Vel ≃ₗᵢ[ℝ] Vel)

/-- The inverse change of orthonormal basis is given by the transpose. -/
theorem coordinate_rotate (i j : Fin 3) : R (basisVec i) j = R.symm (basisVec j) i := by
  simpa [basisVec, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
    R.inner_map_eq_flip (basisVec i) (basisVec j)

/-- The contraction does not depend on the choice of orthonormal basis. -/
theorem contract_rotate (A : Mat) (B : Vel →L[ℝ] Vel →L[ℝ] ℝ) :
    (∑ i, ∑ j, A i j * B (R (basisVec i)) (R (basisVec j))) =
      ∑ k, ∑ l, form A (R.symm (basisVec k)) (R.symm (basisVec l)) *
        B (basisVec k) (basisVec l) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, A i j * (R (basisVec i) k * R (basisVec j) l *
        B (basisVec k) (basisVec l)) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [bilinear_sum]
        simp only [Finset.mul_sum]
    _ = _ := by
      rw [commute_pairs]
      simp only [coordinate_rotate R, form, Finset.sum_mul, mul_assoc]

/-- The second derivative of the pullback by a linear isometry. -/
theorem hessian_rotate {h : Vel → ℝ} (hh : ContDiff ℝ 2 h) (v x y : Vel) :
    fderiv ℝ (fderiv ℝ (h ∘ R)) v x y =
      fderiv ℝ (fderiv ℝ h) (R v) (R x) (R y) := by
  let L : Vel →L[ℝ] Vel := R.toContinuousLinearEquiv.toContinuousLinearMap
  have he := congrArg (fun H => H ![x, y])
    (L.iteratedFDeriv_comp_right (i := 2) hh v (by norm_num))
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at he
  exact he

end Uniqueness

/-- Equation (1.1) is equivariant under simultaneous orthogonal transformations. -/
theorem collision_rotate (R : Vel ≃ₗᵢ[ℝ] Vel) {h : Vel → ℝ} {v : Vel}
    (hh : ContDiff ℝ 2 h) (hi : FiniteCollision h (R v)) :
    collision (h ∘ R) v = collision h (R v) := by
  simp only [collision, Uniqueness.hessian_rotate R hh, Function.comp_apply]
  rw [Uniqueness.contract_rotate]
  simp only [← form_collisionMatrix_rotate R hh.continuous.measurable hi, R.apply_symm_apply,
    form_basisVec_basisVec]

end Landau
