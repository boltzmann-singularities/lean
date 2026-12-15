module

public import BoltzmannBlowup.Fluid.Basic
public import BoltzmannBlowup.Data.GaussianIntegrals
public import BoltzmannBlowup.Regularity.Weights
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The normalised Gaussian and its moments

The normalisation of the weight in `eq:BE` and `sec:regular` (§2) and
the integration by parts identity for computing moments. The main
results are `schwartz_sqrtM`, `integral_M` and `integral_inner_sq_mul_M`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

/-- The Maxwellian is strictly positive. -/
theorem M_pos (v : Vel) : 0 < M v := by
  unfold M
  positivity

/-- The square root weight is strictly positive. -/
theorem sqrtM_pos (v : Vel) : 0 < sqrtM v :=
  Real.sqrt_pos.mpr (M_pos v)

/-- Recover the Maxwellian by squaring its square root. -/
theorem sqrtM_sq (v : Vel) : sqrtM v ^ 2 = M v :=
  Real.sq_sqrt (M_pos v).le

/-- Explicit Gaussian formula for the square root. -/
theorem sqrtM_eq (v : Vel) :
    sqrtM v = Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
      Real.exp (-(‖v‖ ^ 2) / 4) := by
  apply (Real.sqrt_eq_iff_eq_sq (M_pos v).le (by positivity)).mpr
  rw [M, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
  ring_nf

/-- Smoothness of the Maxwellian. -/
theorem contDiff_M : ContDiff ℝ ∞ M :=
  contDiff_const.mul (((contDiff_id.norm_sq ℝ).neg.div_const 2).exp)

/-- Smoothness of its square root. -/
theorem contDiff_sqrtM : ContDiff ℝ ∞ sqrtM := by
  rw [show sqrtM = _ from funext sqrtM_eq]
  exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).neg.div_const 4).exp)

/-- Continuity of the Maxwellian. -/
theorem continuous_M : Continuous M := contDiff_M.continuous

/-- Continuity of its square root. -/
theorem continuous_sqrtM : Continuous sqrtM := contDiff_sqrtM.continuous

/-- The velocity measure has total mass one. -/
theorem integral_M : (∫ v : Vel, M v) = 1 := by
  unfold M
  rw [integral_const_mul, spatial_half_gaussian_integral, neg_div, Real.rpow_neg (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

private theorem gaussian_schwartz (a b : ℝ) (hb : 0 < b) :
    ∃ F : SchwartzMap Vel ℝ, ∀ v, F v = a * Real.exp (-(‖v‖ ^ 2) / b) := by
  let f (v : Vel) := -(‖v‖ ^ 2) / b
  have hf : Function.HasTemperateGrowth f := by
    simp only [f, div_eq_mul_inv]
    exact (Function.hasTemperateGrowth_norm_sq Vel).neg.mul
      (Function.HasTemperateGrowth.const b⁻¹)
  suffices h : ∀ m n : ℕ, ∃ C : ℝ, ∀ v : Vel,
      ‖v‖ ^ m * ‖iteratedFDeriv ℝ n (Real.exp ∘ f) v‖ ≤ C by
    let G : SchwartzMap Vel ℝ := ⟨_, Real.contDiff_exp.comp hf.1, h⟩
    exact ⟨a • G, fun _ => rfl⟩
  intro m n
  obtain ⟨k, C, hC, h⟩ := hf.norm_iteratedFDeriv_le_uniform n
  obtain ⟨A, hA, ha⟩ := BoltzmannBlowup.Regular.poly_exp (m + k * n) (inv_pos.mpr hb)
  refine ⟨n.factorial * (1 + C) ^ n * A, fun v => ?_⟩
  have he (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i Real.exp (f v)‖ ≤ Real.exp (f v) := by
    clear hi
    have h₁ : iteratedDeriv i Real.exp = Real.exp := by
      induction i with
      | zero => exact iteratedDeriv_zero
      | succ i ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h₁, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hd (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i f v‖ ≤ ((1 + C) * (1 + ‖v‖) ^ k) ^ i := by
    refine (h i hin v).trans (le_trans ?_ (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC)
        (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg v)))) (by omega : i ≠ 0)))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg v)
    (le_add_of_nonneg_left zero_le_one) m)
    (norm_iteratedFDeriv_comp_le Real.contDiff_exp hf.1 (by simp) v he hd)
    (norm_nonneg _) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (ha _ (norm_nonneg v)) (Real.exp_pos (f v)).le
  rw [mul_assoc A, ← Real.exp_add, show b⁻¹ * ‖v‖ ^ 2 + f v = 0 by unfold f; ring,
    Real.exp_zero, mul_one, pow_add, pow_mul] at h₁
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n.factorial : ℝ) * (1 + C) ^ n))

/-- The Maxwellian is a Schwartz function. -/
theorem schwartz_M : ∃ F : SchwartzMap Vel ℝ, ∀ v, F v = M v :=
  gaussian_schwartz _ 2 (by norm_num)

/-- The square root Maxwellian is a Schwartz function. -/
theorem schwartz_sqrtM : ∃ F : SchwartzMap Vel ℝ, ∀ v, F v = sqrtM v := by
  simp_rw [sqrtM_eq]
  exact gaussian_schwartz _ 4 (by norm_num)

/-- Integrability of all absolute Maxwellian moments. -/
theorem integrable_norm_pow_mul_M (n : ℕ) :
    Integrable (fun v : Vel => ‖v‖ ^ n * M v) := by
  obtain ⟨F, hF⟩ := schwartz_M
  simpa only [hF, Real.norm_of_nonneg (M_pos _).le] using F.integrable_pow_mul volume n

/-- Every polynomial weight times the square root Maxwellian is integrable. -/
theorem integrable_norm_pow_mul_sqrtM (n : ℕ) :
    Integrable (fun v : Vel => ‖v‖ ^ n * sqrtM v) := by
  obtain ⟨F, hF⟩ := schwartz_sqrtM
  simpa only [hF, Real.norm_of_nonneg (sqrtM_pos _).le] using F.integrable_pow_mul volume n

/-- Integrability of the Maxwellian. -/
theorem integrable_M : Integrable M := by
  simpa using integrable_norm_pow_mul_M 0

/-- Integrability of its square root. -/
theorem integrable_sqrtM : Integrable sqrtM := by
  simpa using integrable_norm_pow_mul_sqrtM 0

/-- Polynomial growth gives integrability against the Maxwellian. -/
theorem integrable_mul_M {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    Integrable (fun v : Vel => f v * M v) := by
  obtain ⟨F, hF⟩ := schwartz_M
  simpa only [SchwartzMap.smulLeftCLM_apply hf, hF, smul_eq_mul] using
    (SchwartzMap.smulLeftCLM ℝ f F).integrable (μ := volume)

/-- Derivative of the standard Gaussian. -/
theorem fderiv_M (v u : Vel) : fderiv ℝ M v u = -⟪v, u⟫ * M v := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) v).norm_sq.neg.mul_const
    (2 : ℝ)⁻¹).exp.const_mul ((2 * Real.pi) ^ (-(3:ℝ) / 2))).fderiv
  unfold M
  simp only [div_eq_mul_inv, id_eq, Pi.neg_apply] at h ⊢
  simp only [h, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
  ring

/-- The inner product with a fixed vector has temperate growth. -/
theorem temperate_inner_right (u : Vel) :
    Function.HasTemperateGrowth (fun v : Vel => ⟪v, u⟫) := by
  simp_rw [real_inner_comm u]
  exact (innerSL ℝ u).hasTemperateGrowth

/-- Gaussian integration by parts in the direction `u`. -/
theorem integral_mul_inner_mul_M {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f)
    (u : Vel) (hf' : Function.HasTemperateGrowth (fun v => fderiv ℝ f v u)) :
    (∫ v : Vel, f v * ⟪v, u⟫ * M v) = ∫ v : Vel, fderiv ℝ f v u * M v := by
  have hid (v : Vel) : f v * fderiv ℝ M v u = -(f v * ⟪v, u⟫ * M v) := by
    rw [fderiv_M]
    ring
  have hi : Integrable (fun v => f v * fderiv ℝ M v u) := by
    simp_rw [hid]
    exact (integrable_mul_M (hf.mul (temperate_inner_right u))).neg
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := M) (v := u) (integrable_mul_M hf') hi (integrable_mul_M hf)
    (fun x _ => hf.1.differentiable (by simp) x)
    (fun x _ => contDiff_M.differentiable (by simp) x)
  simpa only [hid, integral_neg, neg_inj] using h

/-- Covariance of two velocity components. -/
theorem integral_inner_mul_inner_mul_M (u w : Vel) :
    (∫ v : Vel, ⟪v, u⟫ * ⟪v, w⟫ * M v) = ⟪u, w⟫ := by
  have hd (v : Vel) : fderiv ℝ (fun y => ⟪y, u⟫) v w = ⟪u, w⟫ := by
    simp_rw [real_inner_comm u]
    exact congrArg (fun l : Vel →L[ℝ] ℝ => l w) (innerSL ℝ u).fderiv
  rw [integral_mul_inner_mul_M (temperate_inner_right u) w]
  · simp_rw [hd]
    rw [integral_const_mul, integral_M, mul_one]
  · simp_rw [hd]
    exact Function.HasTemperateGrowth.const _

/-- The variance in direction `u` is the square of the norm of `u`. -/
theorem integral_inner_sq_mul_M (u : Vel) :
    (∫ v : Vel, ⟪v, u⟫ ^ 2 * M v) = ‖u‖ ^ 2 := by
  simp_rw [sq ⟪_, u⟫, integral_inner_mul_inner_mul_M, real_inner_self_eq_norm_sq]

end BoltzmannBlowup.Fluid
