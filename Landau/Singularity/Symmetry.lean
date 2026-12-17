module

public import Landau.Construction.Equation
public import Landau.Bernstein.Words
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Consequences of rotational symmetry at the focus

For radial scalar fields, the Hessian at zero is a scalar multiple of
the inner product. We apply this to the two coordinate slices of g,
as well as to the scalar trace of a matrix convolution.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace

namespace Landau.Singularity

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}

/-- Restriction of a differentiable scalar field to a line. -/
theorem line_hasDerivAt (hF : Differentiable ℝ F) (x e : E) (a : ℝ) :
    HasDerivAt (fun r : ℝ => F (x + r • e)) (fderiv ℝ F (x + a • e) e) a := by
  have h : HasDerivAt (fun r : ℝ => x + r • e) e a := by
    simpa using ((hasDerivAt_id' a).smul_const e).const_add x
  exact (hF _).hasFDerivAt.comp_hasDerivAt a h

/-- First derivative along a ray with no unit-vector assumption. -/
theorem ray_deriv (hF : Differentiable ℝ F) (e : E) (a : ℝ) :
    deriv (fun r : ℝ => F (r • e)) a = fderiv ℝ F (a • e) e := by
  simpa using (line_hasDerivAt hF 0 e a).deriv

/-- Second derivative along a ray with no unit-vector assumption. -/
theorem ray_second (hF : ContDiff ℝ ∞ F) (e : E) (a : ℝ) :
    deriv (deriv (fun r : ℝ => F (r • e))) a = fderiv ℝ (fderiv ℝ F) (a • e) e e := by
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he : Differentiable ℝ (fun x => fderiv ℝ F x e) := hd.clm_apply (differentiable_const _)
  rw [funext (ray_deriv (hF.differentiable (by simp)) e),
    ray_deriv he e, fderiv_clm_apply (hd _) (differentiableAt_const e)]
  simp

end Lines

section Symmetry

variable {F : Vel → ℝ}

/-- Radiality equates the restrictions to rays of equal speed. -/
theorem radial_ray_eq (hr : Function.IsRadial F) {e d : Vel} (h : ‖e‖ = ‖d‖) :
    (fun r : ℝ => F (r • e)) = (fun r : ℝ => F (r • d)) := by
  funext r
  exact hr (by simp only [norm_smul, h])

/-- A differentiable radial function has zero first derivatives at zero. -/
theorem radial_deriv_zero (hr : Function.IsRadial F) (hf : Differentiable ℝ F) (e : Vel) :
    fderiv ℝ F 0 e = 0 := by
  have h := congrArg (fun f => deriv f 0) (radial_ray_eq hr (norm_neg e))
  simp only [ray_deriv hf, zero_smul, map_neg] at h
  linarith

/-- Value on the diagonal of the Hessian of a radial function at zero. -/
theorem radial_diagonal (hr : Function.IsRadial F) (hf : ContDiff ℝ ∞ F) (e : Vel) :
    fderiv ℝ (fderiv ℝ F) 0 e e =
      fderiv ℝ (fderiv ℝ F) 0 (basisVec 0) (basisVec 0) * ‖e‖ ^ 2 := by
  have he : ‖e‖ = ‖‖e‖ • basisVec 0‖ := by simp [norm_smul]
  have h := congrArg (fun f => deriv (deriv f) 0) (radial_ray_eq hr he)
  simp only [ray_second hf, zero_smul, map_smul, smul_apply, smul_eq_mul] at h
  rw [h]
  ring

/-- The complete radial Hessian formula by polarization. -/
theorem radial_hessian (hr : Function.IsRadial F) (hf : ContDiff ℝ ∞ F) (e d : Vel) :
    fderiv ℝ (fderiv ℝ F) 0 e d =
      fderiv ℝ (fderiv ℝ F) 0 (basisVec 0) (basisVec 0) * ⟪e, d⟫ := by
  have h := radial_diagonal hr hf (e + d)
  simp only [map_add, add_apply] at h
  rw [hf.contDiffAt.isSymmSndFDerivAt (by simp) d e,
    radial_diagonal hr hf e, radial_diagonal hr hf d, norm_add_sq_real] at h
  linarith only [h]

/-- The matrix in the standard orthonormal basis is scalar. -/
theorem radial_hessian_entry (hr : Function.IsRadial F) (hf : ContDiff ℝ ∞ F)
    (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ F) 0 (basisVec i) (basisVec j) =
      if i = j then fderiv ℝ (fderiv ℝ F) 0 (basisVec 0) (basisVec 0) else 0 := by
  have h : ⟪basisVec i, basisVec j⟫ = if i = j then 1 else 0 := by
    simp [basisVec, EuclideanSpace.inner_single_left, PiLp.single_apply]
  rw [radial_hessian hr hf, h]
  split <;> simp

end Symmetry

/-- The spatial Hessian on the zero velocity slice is the restriction
of the Hessian in phase space. -/
theorem space_hessian {F : Phase → ℝ} (hf : ContDiff ℝ ∞ F) (x e d : Vel) :
    fderiv ℝ (fderiv ℝ (fun y : Vel => F (y, 0))) x e d =
      fderiv ℝ (fderiv ℝ F) (x, 0) (e, 0) (d, 0) := by
  let L := ContinuousLinearMap.inl ℝ Vel Vel
  have h := congrArg (fun A => A ![e, d]) (L.iteratedFDeriv_comp_right (i := 2) hf x (by simp))
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using! h

/-- The velocity Hessian on the zero space slice in moving coordinates. -/
theorem vel_hessian {F : Phase → ℝ} (hf : ContDiff ℝ ∞ F) (v e d : Vel) :
    fderiv ℝ (fderiv ℝ (fun w : Vel => F (0, w))) v e d =
      fderiv ℝ (fderiv ℝ F) (0, v) (0, e) (0, d) := by
  simpa using velocity_slice_hessian hf 0 0 v e d

/-- Smoothness on the spatial slice. -/
theorem space_smooth {F : Phase → ℝ} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : Vel => F (x, 0)) := hf.comp (contDiff_id.prodMk contDiff_const)

/-- Smoothness on the velocity slice. -/
theorem vel_smooth {F : Phase → ℝ} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun v : Vel => F (0, v)) := hf.comp (contDiff_const.prodMk contDiff_id)

variable {g : ℝ → Phase → ℝ} {t : ℝ}

/-- Radiality of the spatial restriction at v=0. -/
theorem space_radial (hr : RotationInvariant g) (ht : t ∈ Ico (0 : ℝ) 1) :
    Function.IsRadial (fun y : Vel => g t (y, 0)) := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro R
  funext y
  simpa using hr t ht R y 0

/-- Radiality of the velocity restriction at y=0. -/
theorem vel_radial (hr : RotationInvariant g) (ht : t ∈ Ico (0 : ℝ) 1) :
    Function.IsRadial (fun v : Vel => g t (0, v)) := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro R
  funext v
  simpa using hr t ht R 0 v

end Landau.Singularity
