module

public import BoltzmannSoft.Regularity.Partner

/-!
# The scaled partner integral in the product estimate

Section 2.4, `eq:product` (2.8). Theorem `soft_convolution_uniform` gives
the Gaussian convolution estimate for every real polynomial exponent N,
including N ≥ 0 as stated in the paper. Theorem `partner_scaling` gives
the exact factor (1−t)^(−p) from the change of variables to the partner's
transported position. The proof of the product inequality itself uses
the direct upper bound in `partner_integral_uniform`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric

namespace BoltzmannSoft.Regular

/-- Gaussian with the polynomial factor occurring after (2.8). -/
def polynomialGaussian (N : ℝ) (z : Vel) : ℝ :=
  (1 + ‖z‖) ^ N * Real.exp (-(‖z‖ ^ 2) / 2)

private theorem polynomialGaussian_nonneg (N : ℝ) (z : Vel) : 0 ≤ polynomialGaussian N z := by
  unfold polynomialGaussian
  positivity

private theorem polynomialGaussian_bound (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Vel, polynomialGaussian N z ≤ C * Real.exp (-(‖z‖ ^ 2) / 4) := by
  obtain ⟨C,hC,h⟩ := poly_exp ⌈N⌉₊ (by norm_num : 0 < (1:ℝ)/4)
  refine ⟨C,hC,fun z => ?_⟩
  have he := Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (norm_nonneg z) : 1 ≤ 1 + ‖z‖) (Nat.le_ceil N)
  rw [Real.rpow_natCast] at he
  unfold polynomialGaussian
  refine (mul_le_mul_of_nonneg_right (he.trans (h _ (norm_nonneg z))) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- Uniformity in the centre Y of the convolution by the singular
relative speed. The bound is uniform in the angular density as well. -/
theorem soft_convolution_uniform (k₀ : Kernel) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → ∀ y : Vel,
      Integrable (fun z => speed k (y-z) * polynomialGaussian N z) ∧
      (∫ z, speed k (y-z) * polynomialGaussian N z) ≤ C := by
  obtain ⟨A,hA,h⟩ := polynomialGaussian_bound N
  let g := fun z : Vel => Real.exp (-(‖z‖ ^ 2) / 4)
  have hg : Integrable g := by
    have ha := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num) 0 (0 : Vel)
    refine ha.norm.congr (Eventually.of_forall fun w => ?_)
    simp only [g, Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    ring
  have hG : 0 ≤ ∫ z, g z := integral_nonneg fun _ => (Real.exp_pos _).le
  have hS : 0 ≤ ∫ z, nearSpeed k₀ z :=
    integral_nonneg fun z => indicator_nonneg (fun x _ => speed_nonneg k₀ x) z
  refine ⟨A * ((∫ z, nearSpeed k₀ z) + ∫ z, g z),by positivity,fun k hk y => ?_⟩
  have he : nearSpeed k₀ = nearSpeed k := by unfold nearSpeed speed; rw [hk]
  rw [he]
  have hn := (nearSpeed_integrable k).comp_sub_left y
  have hm : Integrable (fun z => A * (nearSpeed k (y-z) + g z)) := (hn.add hg).const_mul A
  have hb (z : Vel) : speed k (y-z) * polynomialGaussian N z ≤
      A * (nearSpeed k (y-z) + g z) := by
    refine (mul_le_mul_of_nonneg_left (h z) (speed_nonneg ..)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    by_cases hz : y-z ∈ ball (0 : Vel) 1
    · have hl : g z ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      rw [nearSpeed,indicator_of_mem hz]
      exact (mul_le_of_le_one_right (speed_nonneg ..) hl).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hl : 1 ≤ ‖y-z‖ := le_of_not_gt (by simpa only [mem_ball,dist_zero_right] using hz)
      rw [nearSpeed,indicator_of_notMem hz,zero_add]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos hl k.nonpos)
  have hf : Measurable (fun z => speed k (y-z) * polynomialGaussian N z) :=
    ((speed_measurable k).comp (measurable_const.sub measurable_id)).mul
      (by unfold polynomialGaussian; fun_prop)
  have hi : Integrable (fun z => speed k (y-z) * polynomialGaussian N z) := by
    refine hm.mono' hf.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (speed_nonneg ..) (polynomialGaussian_nonneg ..))]
    exact hb z
  refine ⟨hi,(integral_mono hi hm hb).trans_eq ?_⟩
  rw [integral_const_mul,integral_add hn hg,integral_sub_left_eq_self]

/-- Absolute convergence and exact change of variables with p = 3 + γ,
including the relative speed factor. -/
theorem partner_scaling (k : Kernel) (N : ℝ) {t : ℝ} (ht : t < 1) (y : Vel) :
    Integrable (fun u => speed k u * polynomialGaussian N (y + (1-t) • u)) ∧
    (∫ u, speed k u * polynomialGaussian N (y + (1-t) • u)) =
      (1-t) ^ (-degree k) * ∫ z, speed k (y-z) * polynomialGaussian N z := by
  let F := fun z => speed k (y-z) * polynomialGaussian N z
  have ha := sub_pos.mpr ht
  have he (u : Vel) : speed k u * polynomialGaussian N (y + (1-t) • u) =
      (1-t) ^ (-k.γ) * F (y + (1-t) • u) := by
    unfold F speed
    rw [show y - (y + (1-t) • u) = -((1-t) • u) by abel,norm_neg,norm_smul,
      Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _),
      Real.rpow_neg ha.le, ← mul_assoc, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ha k.γ).ne']
  obtain ⟨_,_,h⟩ := soft_convolution_uniform k N
  have hi : Integrable F := (h k rfl y).1
  simp_rw [he]
  refine ⟨((hi.comp_add_left y).comp_smul ha.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun u => F (y+u)) _
    (hR := ha.le),integral_add_left_eq_self,show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul,degree,Real.rpow_neg ha.le,Real.rpow_neg ha.le,Real.rpow_add ha,Real.rpow_ofNat,mul_inv]
  unfold F
  ring

end BoltzmannSoft.Regular
