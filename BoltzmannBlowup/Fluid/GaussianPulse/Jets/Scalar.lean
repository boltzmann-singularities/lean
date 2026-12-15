module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Bound

/-!
# Gaussian and annular factors of the phase estimates

In `eq:pulse` (3.4), the Gaussian divided by its initial value has bounded
derivatives in the local increment because the scalar product with the
position is scaled by the step size. This gives `gaussian_bound`. The
cutoff `ζ` is handled by an independent smooth model on a compact ball.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Gaussian divided by its value at the base point. -/
def gaussianModel (x : (Vel × ℝ) × Phase) : ℝ :=
  Real.exp (-(2*⟪x.1.1,x.2.1⟫ + x.1.2^2 * ‖x.2.1‖^2))

/-- Smooth family of Gaussian ratios. -/
theorem gaussianModel_smooth : ContDiff ℝ ∞ gaussianModel := by
  have hu : ContDiff ℝ ∞ (fun x : (Vel × ℝ) × Phase => x.1.1) := by fun_prop
  have ha : ContDiff ℝ ∞ (fun x : (Vel × ℝ) × Phase => x.1.2) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun x : (Vel × ℝ) × Phase => x.2.1) := by fun_prop
  exact ((contDiff_const.mul (hu.inner ℝ hv)).add ((ha.pow 2).mul (hv.norm_sq ℝ))).neg.exp

/-- Every local Gaussian derivative has the original Gaussian bound. -/
theorem gaussian_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ p : Phase,
      Bound m (fun q => gaussian n (vary n p q).1) (C * gaussian n p.1) := by
  obtain ⟨C,hC,hc⟩ := Bound.model gaussianModel_smooth m
  refine ⟨C,hC,fun n p => ?_⟩
  let a := step n p
  let y := radius n • p.1
  have hp := (step_pos n p).le
  have hy : ‖a • y‖ ≤ 4 := by
    rw [norm_smul_of_nonneg hp,show y = radius n • p.1 from rfl,
      norm_smul_of_nonneg (radius_pos n).le,mul_left_comm]
    exact (mul_le_of_le_one_left (by positivity) (radius_le_one n)).trans
      ((step_mul_norm n p).trans (by norm_num))
  refine hc (a • y,a) (by rw [Prod.norm_def,Real.norm_of_nonneg hp]; exact max_le hy ((step_le n p).trans (by norm_num)))
    _ _ (Real.exp_pos _).le (Eventually.of_forall fun q => ?_)
  dsimp only
  have he : radius n • (vary n p q).1 = y + a • q.1 := by
    rw [vary_eq,smul_add,smul_smul]
    rfl
  rw [gaussian,gaussian,he,gaussianModel,← Real.exp_add]
  change Real.exp (-‖y + a • q.1‖^2) =
    Real.exp (-‖y‖^2 + -(2*⟪a • y,q.1⟫ + a^2 * ‖q.1‖^2))
  rw [norm_add_sq_real,norm_smul_of_nonneg (show 0 ≤ a from hp),real_inner_smul_right,
    show ⟪a • y,q.1⟫ = a * ⟪y,q.1⟫ from real_inner_smul_left _ _ _]
  congr 1
  ring

/-- Local model of the velocity cutoff. -/
def cutoffModel (x : (Vel × ℝ) × Phase) : ℝ := ζ ‖x.1.1 + x.1.2 • x.2.2‖

/-- Smoothness including when the shifted velocity vanishes. -/
theorem cutoffModel_smooth : ContDiff ℝ ∞ cutoffModel := by
  have h : ContDiff ℝ ∞ (fun x : (Vel × ℝ) × Phase => ‖x.1.1+x.1.2 • x.2.2‖^2) :=
    (show ContDiff ℝ ∞ (fun x : (Vel × ℝ) × Phase => x.1.1+x.1.2 • x.2.2) by fun_prop).norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul h).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub h))

/-- Uniform derivative bounds on the annular cutoff. -/
theorem cutoff_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ p : Phase, ‖p.2‖ ≤ 4*speed n →
      Bound m (fun q => ζ (‖(vary n p q).2‖ / speed n)) C := by
  obtain ⟨C,hC,hc⟩ := Bound.model cutoffModel_smooth m
  refine ⟨C,hC,fun n p h => ?_⟩
  have hp := speed_pos n
  have hs := step_pos n p
  have ha : ‖(speed n)⁻¹ • p.2‖ ≤ 4 := by
    rw [norm_smul_of_nonneg (by positivity),← div_eq_inv_mul,div_le_iff₀ hp]
    exact h
  have hb : ‖(speed n)⁻¹ * step n p‖ ≤ 4 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left hs.le (inv_le_one_of_one_le₀ (one_le_speed n))).trans
      ((step_le n p).trans (by norm_num))
  rw [← mul_one C]
  refine hc ((speed n)⁻¹ • p.2,(speed n)⁻¹ * step n p)
    (by rw [Prod.norm_def]; exact max_le ha hb) _ _ zero_le_one (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [one_mul,cutoffModel,div_eq_inv_mul,← norm_smul_of_nonneg (inv_nonneg.mpr hp.le),
    vary_eq,smul_add,smul_smul]

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
