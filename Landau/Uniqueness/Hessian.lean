module

public import Landau.Bernstein.Contraction
public import Landau.Construction.Equation

/-!
# Velocity tests for uniqueness

Section 4.1 of `sec:proof`. A competitor need only have two continuous
derivatives in velocity, at fixed time and position. At an upper contact
of a difference with a multiple of the transported profile, the Hessian
test gives a one-sided estimate for the frozen collision operator.
-/

@[expose] public section
noncomputable section

namespace Landau.Uniqueness

/-- Contraction of a fixed matrix with the velocity Hessian. -/
def applyMatrix (A : Mat) (f : Vel → ℝ) (v : Vel) : ℝ :=
  ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) v (basisVec i) (basisVec j)

variable {h f p : Vel → ℝ} {v : Vel} {A : Mat}

/-- The nondivergence form of (1.1) with the matrix term displayed. -/
theorem collision_eq (h : Vel → ℝ) (v : Vel) :
    collision h v = applyMatrix (collisionMatrix h v) h v + 8 * Real.pi * h v ^ 2 := rfl

/-- Linearity in the frozen matrix. -/
theorem applyMatrix_sub_left (A B : Mat) (h : Vel → ℝ) (v : Vel) :
    applyMatrix (A - B) h v = applyMatrix A h v - applyMatrix B h v := by
  simp only [applyMatrix, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of the velocity Hessian on twice differentiable functions. -/
theorem applyMatrix_sub (A : Mat) (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (v : Vel) :
    applyMatrix A (h - f) v = applyMatrix A h v - applyMatrix A f v := by
  have he : fderiv ℝ (h - f) = fderiv ℝ h - fderiv ℝ f :=
    funext fun w => fderiv_sub (hh.differentiable (by norm_num) w)
      (hf.differentiable (by norm_num) w)
  have dh := (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  simp only [applyMatrix, he, fderiv_sub dh df, sub_apply,
    mul_sub, Finset.sum_sub_distrib]

/-- Pull a constant factor out of the Hessian. -/
theorem applyMatrix_smul (A : Mat) (c : ℝ) (hh : ContDiff ℝ 2 h) (v : Vel) :
    applyMatrix A (c • h) v = c * applyMatrix A h v := by
  have he : fderiv ℝ (c • h) = c • fderiv ℝ h :=
    funext fun w => fderiv_const_smul (hh.differentiable (by norm_num) w) c
  have dh := (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v
  simp only [applyMatrix, he, fderiv_const_smul dh, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A positive semidefinite matrix applied to a Hessian is nonpositive
at a maximum in the velocity slice. -/
theorem applyMatrix_nonpos (hA : A.PosSemidef) (hh : ContDiff ℝ 2 h)
    (hmax : ∀ w, h w ≤ h v) : applyMatrix A h v ≤ 0 := by
  obtain ⟨m, a, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  simp only [applyMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial,
    Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos fun k _ => ?_
  have hk := Bernstein.hessian_nonpos_of_max hh hmax (∑ i, a k i • basisVec i)
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum] at hk
  rw [Finset.sum_comm] at hk
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hk

/-- Test the signed difference against any smooth comparison function. -/
theorem applyMatrix_at_contact (hA : A.PosSemidef) (hh : ContDiff ℝ 2 h)
    (hf : ContDiff ℝ 2 f) (hp : ContDiff ℝ 2 p) (σ b : ℝ)
    (hmax : ∀ w, σ * (h w - f w) - b * p w ≤ σ * (h v - f v) - b * p v) :
    σ * (applyMatrix A h v - applyMatrix A f v) ≤ b * applyMatrix A p v := by
  have hs : ContDiff ℝ 2 (σ • (h - f)) := contDiff_const.smul (hh.sub hf)
  have hb : ContDiff ℝ 2 (b • p) := contDiff_const.smul hp
  have hi := applyMatrix_nonpos (h := σ • (h - f) - b • p) (v := v) hA (hs.sub hb) hmax
  rw [applyMatrix_sub A hs hb, applyMatrix_smul (h := h - f) _ σ (hh.sub hf),
    applyMatrix_sub _ hh hf, applyMatrix_smul _ b hp] at hi
  exact sub_nonpos.mp hi

/-- A scalar potential estimate for the matrix cancels the two derivative
costs in the Hessian. -/
theorem abs_applyMatrix_le {M F l : ℝ} (hF : 0 ≤ F)
    (hA : ∀ i j, |A i j| * l ^ 2 ≤ M)
    (hf : ∀ i j, |fderiv ℝ (fderiv ℝ f) v (basisVec i) (basisVec j)| ≤ F * l ^ 2) :
    |applyMatrix A f v| ≤ 9 * (M * F) := by
  refine Bernstein.abs_sum_matrix fun i j => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hf i j) (abs_nonneg _)).trans ?_
  rw [mul_comm F, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hA i j) hF

end Landau.Uniqueness
