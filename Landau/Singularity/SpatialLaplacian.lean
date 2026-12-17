module

public import Landau.Singularity.RadialData

/-!
# The spatial Laplacian of the incoming datum

The diagonal phase-space derivative is evaluated on each affine line
parallel to a spatial coordinate. Summing over the three coordinates
recovers the main radial term of `eq:k` and a bounded error from the
exponential localization factor.
-/

@[expose] public section
noncomputable section

open Real
open scoped ContDiff RealInnerProductSpace

namespace Landau.Singularity

/-- Second derivative along a line, with arbitrary base point. -/
theorem line_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (q e : E) (r : ℝ) :
    deriv (deriv (fun a : ℝ => F (q + a • e))) r =
      fderiv ℝ (fderiv ℝ F) (q + r • e) e e := by
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he : Differentiable ℝ (fun x => fderiv ℝ F x e) := hd.clm_apply (differentiable_const _)
  rw [funext (fun a => (line_hasDerivAt (hF.differentiable (by simp)) q e a).deriv),
    (line_hasDerivAt he q e r).deriv, fderiv_clm_apply (hd _) (differentiableAt_const e)]
  simp

namespace RadialData

/-- The scalar profile agrees with the phase-space function. -/
theorem profile_eq_P (y v : Vel) :
    profile (B (bracket v)) (D (bracket v)) (‖y‖ ^ 2) = P y v := by
  have hd := D_pos (bracket_pos v)
  rw [P, Phi, norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_pow, one_div, ← inv_pow]
  rfl

/-- The squared spatial distance along a coordinate line. -/
def lineSq (y : Vel) (i : Fin 3) (r : ℝ) : ℝ := ‖y + r • basisVec i‖ ^ 2

/-- Squared distance at the base point. -/
@[simp] theorem lineSq_zero (y : Vel) (i : Fin 3) : lineSq y i 0 = ‖y‖ ^ 2 := by
  simp [lineSq]

/-- The derivative of the squared distance uses the ith coordinate. -/
theorem lineSq_deriv (y : Vel) (i : Fin 3) (r : ℝ) :
    HasDerivAt (lineSq y i) (2 * (y i + r)) r := by
  have he := (((hasDerivAt_id' r).smul_const (basisVec i)).const_add y).norm_sq
  have h (x : Vel) : ⟪x, basisVec i⟫ = x i := by simp [basisVec, EuclideanSpace.inner_single_right]
  simpa only [one_smul, h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
    ↓reduceIte, mul_one] using! he

/-- First derivative of the transported scalar profile along the line. -/
theorem profile_line_deriv (a d : ℝ) (y : Vel) (i : Fin 3) (r : ℝ) :
    deriv (fun t => profile a d (lineSq y i t)) r =
      profile a d (lineSq y i r) * first d (lineSq y i r) * (2 * (y i + r)) :=
  ((profile_deriv a d (show 0 ≤ lineSq y i r from sq_nonneg _)).comp r (lineSq_deriv y i r)).deriv

/-- The coordinate second derivative on a line, at its base point. -/
theorem profile_line_second (a d : ℝ) (y : Vel) (i : Fin 3) :
    deriv (deriv (fun t => profile a d (lineSq y i t))) 0 =
      2 * profile a d (‖y‖ ^ 2) * first d (‖y‖ ^ 2) +
      (y i) ^ 2 * (4 * profile a d (‖y‖ ^ 2) * second d (‖y‖ ^ 2)) := by
  have hz : 0 ≤ lineSq y i 0 := sq_nonneg _
  have h := ((profile_second a d hz).comp 0 (lineSq_deriv y i 0)).fun_mul
    (((hasDerivAt_id' 0).const_add (y i)).const_mul 2)
  simp only [Function.comp_apply, lineSq_zero, add_zero] at h
  rw [funext (profile_line_deriv a d y i), h.deriv]
  ring

/-- One diagonal component of the spatial Hessian of the datum. -/
theorem initial_second (y v : Vel) (i : Fin 3) :
    mixed (xx i i) 1 initial (y, v) =
      2 * P y v * first (D (bracket v)) (‖y‖ ^ 2) +
      (y i) ^ 2 * (4 * P y v * second (D (bracket v)) (‖y‖ ^ 2)) := by
  have hF : (fun r : ℝ => initial ((y, v) + r • (basisVec i, (0 : Vel)))) =
      (fun r => profile (B (bracket v)) (D (bracket v)) (lineSq y i r)) := by
    funext r
    simp [initial, lineSq, profile_eq_P]
  have h := line_second smooth_initial (y, v) (basisVec i, 0) 0
  rw [hF, profile_line_second, profile_eq_P, zero_smul, add_zero] at h
  rw [mixed_xx]
  exact h.symm

end RadialData

open RadialData

/-- The space Laplacian as an unscaled word sum. -/
def initialLaplacian (q : Phase) : ℝ := ∑ i, mixed (xx i i) 1 initial q

/-- The principal term coming from two derivatives on Φ. -/
def leadingLaplacian (q : Phase) : ℝ :=
  B (bracket q.2) * D (bracket q.2) ^ 2 * psy (‖q.1‖ * D (bracket q.2)) *
    exp (1 - bracket q.1)

/-- Exact decomposition into the principal part and an exponential error. -/
theorem initialLaplacian_eq (q : Phase) :
    initialLaplacian q = leadingLaplacian q +
      P q.1 q.2 * remainder (D (bracket q.2)) (‖q.1‖ ^ 2) := by
  obtain ⟨y, v⟩ := q
  have he : ∑ i, y i ^ 2 = ‖y‖ ^ 2 := by
    simpa only [sq] using (inner_eq_sum y y).symm.trans (real_inner_self_eq_norm_sq y)
  let d := D (bracket v)
  let z := ‖y‖ ^ 2
  calc
    _ = P y v * (6 * first d z + 4 * z * second d z) := by
      simp only [initialLaplacian, initial_second, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, he, d, z]
      norm_num
      ring
    _ = _ := by
      have h := rational_eq_psy (B (bracket v)) d ‖y‖
      rw [show profile (B (bracket v)) d (‖y‖ ^ 2) = P y v from profile_eq_P y v] at h
      rw [laplacian_split, mul_add, show z = ‖y‖ ^ 2 from rfl, h]
      rfl

/-- Globally the discarded terms are bounded by 25P. -/
theorem abs_initialLaplacian_error (q : Phase) :
    |initialLaplacian q - leadingLaplacian q| ≤ 25 * P q.1 q.2 := by
  rw [initialLaplacian_eq, add_sub_cancel_left, abs_mul, abs_of_pos (P_pos _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_remainder_le _ (sq_nonneg _)) (P_pos _ _).le

end Landau.Singularity
