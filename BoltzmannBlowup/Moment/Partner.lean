module

public import BoltzmannBlowup.Moment.Kernel
public import BoltzmannBlowup.Characteristics.Line
public import BoltzmannBlowup.Data.Analytic

/-!
# A single outgoing partner on a free characteristic

For `eq:moment` in §2.9, first take the larger outgoing bracket
and put the velocity weight there. Integrate the Gaussian at the
other outgoing velocity. Its relative speed with respect to the
line factors into the incoming speed times half the chord.
`moment_gaussian_factor` keeps the angular singularity in extended
values, so the exactly antipodal case needs no exception.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- On the region V' ≥ U', energy conservation allows the weight V^γ to be
transferred to the first outgoing velocity. -/
theorem moment_weight_le (k : Kernel) (v w σ : Vel) (hu : ‖σ‖ = 1)
    (hs : bracket (postW v w σ) ≤ bracket (postV v w σ)) :
    ENNReal.ofReal (bracket v ^ k.γ) ≤ 2 * ENNReal.ofReal (bracket (postV v w σ) ^ k.γ) := by
  have hb := bracket_pos (postV v w σ)
  have hc := pow_le_pow_left₀ (bracket_pos _).le hs 2
  have hsq : bracket v ^ 2 ≤ (2 * bracket (postV v w σ)) ^ 2 := by
    rw [mul_pow]
    simp only [bracket_sq] at hc ⊢
    linarith only [hc, collision_energy v w σ hu, sq_nonneg ‖w‖, sq_nonneg ‖postV v w σ‖]
  have hv := (Real.le_sqrt_of_sq_le hsq).trans (Real.sqrt_sq (by positivity)).le
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (bracket_pos v).le hv k.nonneg).trans ?_
  rw [Real.mul_rpow (by norm_num) hb.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) k.le_one).trans_eq
      (Real.rpow_one _)) (Real.rpow_nonneg hb.le _)

private theorem partner_chord (v w σ : Vel) (h : 0 < ‖v - w‖) :
    ‖postW v w σ - v‖ = ‖v - w‖ / 2 * ‖‖v - w‖⁻¹ • (v - w) + σ‖ := by
  have he : v - postW v w σ =
      (1 / 2 : ℝ) • (‖v - w‖ • (‖v - w‖⁻¹ • (v - w) + σ)) := by
    rw [smul_add, smul_inv_smul₀ h.ne', postW]
    module
  rw [norm_sub_rev, he, norm_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_of_nonneg h.le]
  ring

private theorem gaussian_lintegral_le (t : ℝ) (Y y : Vel) :
    (∫⁻ u in Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-‖Y + (1 - u) • y‖ ^ 2))) ≤
      2 * (ENNReal.ofReal ‖y‖)⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
      ENNReal.mul_top two_ne_zero]
    exact le_top
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-‖Y + (1 - u) • y‖ ^ 2)) (Icc 0 t) :=
    Continuous.integrableOn_Icc (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrable
    (ae_of_all _ fun u => (Real.exp_pos _).le)]
  conv_rhs => lhs; rw [← ENNReal.ofReal_ofNat 2]
  rw [← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hy),
    ← ENNReal.ofReal_mul (by norm_num), ← div_eq_mul_inv]
  exact ENNReal.ofReal_le_ofReal ((gaussian_line_bound_on t Y y hy).trans
    (div_le_div_of_nonneg_right SmallData.gaussian_factor.2 (norm_nonneg _)))

/-- The speed factor times the partner Gaussian integrated in time is
bounded by a translated power and the reciprocal angular chord. -/
theorem moment_gaussian_factor (k : Kernel) (t : ℝ) (x v w σ : Vel) (h : w ≠ v) :
    ENNReal.ofReal (‖v - w‖ ^ k.γ) *
        (∫⁻ u in Icc (0 : ℝ) t, ENNReal.ofReal (Real.exp
          (-‖focusY u (flight t u x v) (postW v w σ)‖ ^ 2))) ≤
      4 * ENNReal.ofReal (‖v - w‖ ^ (k.γ - 1)) * invChord (v - w) σ := by
  have hp : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  simp only [partner_on_line]
  refine (mul_le_mul_right (gaussian_lintegral_le t (focusY t x v) (postW v w σ - v)) _).trans_eq ?_
  rw [partner_chord v w σ hp, ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.inv_div (.inl ENNReal.ofNat_ne_top) (.inl two_ne_zero),
    Real.rpow_sub_one hp.ne', ENNReal.ofReal_div_of_pos hp, invChord]
  simp only [div_eq_mul_inv]
  ring

end BoltzmannBlowup
