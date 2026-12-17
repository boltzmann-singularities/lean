module

public import BoltzmannSoft.Angular.Critical
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The scalar logarithmic integral

Section 2.2, `eq:log` (2.6). The estimate `log_tail_bound` keeps the exact
logarithmic correction L(r) = log(e+r) and includes the additive one on the left.
Split at |1−t|⁻¹. On the near interval use the explicit primitive in
`Critical.mass_integral`. On the far ray use the Gaussian at its natural scale.
This calculation also applies to the dimension-two remark, since its radial
integrand is the same.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace BoltzmannSoft

/-- The scalar integrand in (2.6), with a Gaussian of strength c. -/
def logTail (c t r : ℝ) : ℝ :=
  1 / (r * log (exp 1 + r) ^ (9 / 10 : ℝ)) * exp (-c * (1 - t) ^ 2 * r ^ 2)

/-- Positivity of the logarithmic correction on the ray of integration. -/
theorem one_le_tail_log {r : ℝ} (hr : 2 ≤ r) : 1 ≤ log (exp 1 + r) := by
  have h : 0 ≤ r := le_trans (by norm_num) hr
  exact (log_exp 1).symm.le.trans (log_le_log (exp_pos 1) (le_add_of_nonneg_right h))

/-- Positivity of the integrand on its domain. -/
theorem logTail_nonneg (c t : ℝ) {r : ℝ} (hr : 2 ≤ r) : 0 ≤ logTail c t r := by
  have h := zero_lt_one.trans_le (one_le_tail_log hr)
  have h' : 0 < r := lt_of_lt_of_le (by norm_num) hr
  unfold logTail
  positivity

private theorem gaussian_ray {c τ : ℝ} (hc : 0 < c) (ht : 0 < τ) :
    Integrable (fun r : ℝ => τ * exp (-c * τ ^ 2 * r ^ 2)) ∧
    (∫ r : ℝ, τ * exp (-c * τ ^ 2 * r ^ 2)) = √(π / c) := by
  have h := integrable_exp_neg_mul_sq (mul_pos hc (sq_pos_of_pos ht))
  simp only [neg_mul c]
  refine ⟨h.const_mul τ, ?_⟩
  rw [integral_const_mul, integral_gaussian, ← div_div, Real.sqrt_div (by positivity),
    Real.sqrt_sq ht.le, mul_div_cancel₀ _ ht.ne']

private theorem core_integral (τ : ℝ) :
    (∫ r in Icc (2 : ℝ) τ⁻¹, Critical.mass r) ≤ 10 * |log τ| ^ (1 - 9 / 10 : ℝ) := by
  rcases le_or_gt 2 τ⁻¹ with h | h
  · have hn := log_nonneg ((show (1 : ℝ) ≤ 2 by norm_num).trans h)
    have hp := Real.rpow_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (1 / 10)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      Critical.mass_integral h, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num]
    have he : |log τ| = log τ⁻¹ := by
      rw [log_inv] at hn ⊢
      exact abs_of_nonpos (neg_nonneg.mp hn)
    rw [he]
    linarith only [hp]
  rw [Icc_eq_empty_of_lt h, setIntegral_empty]
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem logTail_dom {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ≠ 1) {r : ℝ} (hr : 2 ≤ r) :
    logTail c t r ≤
      (Icc 2 |1 - t|⁻¹).indicator Critical.mass r +
        |1 - t| * exp (-c * |1 - t| ^ 2 * r ^ 2) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hr' := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hr
  have hr0 := zero_lt_one.trans hr'
  have hl := log_pos hr'
  have hL := zero_lt_one.trans_le (one_le_tail_log hr)
  rw [logTail, sq_abs]
  rcases le_or_gt r |1 - t|⁻¹ with h | h
  · rw [indicator_of_mem (show r ∈ Icc 2 |1 - t|⁻¹ from ⟨hr, h⟩)]
    have he : exp (-c * (1 - t) ^ 2 * r ^ 2) ≤ 1 :=
      exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
    refine le_add_of_le_of_nonneg ((mul_le_of_le_one_right (by positivity) he).trans ?_)
      (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hl.le (log_le_log hr0 (le_add_of_nonneg_left (exp_pos _).le))
        (by norm_num : (0 : ℝ) ≤ 9 / 10)) hr0.le)
  · rw [indicator_of_notMem (show r ∉ Icc 2 |1 - t|⁻¹ from fun hr => h.not_ge hr.2), zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hb := Real.one_le_rpow (one_le_tail_log hr) (by norm_num : (0 : ℝ) ≤ 9 / 10)
    refine (one_div_le_one_div_of_le hr0 (le_mul_of_one_le_right hr0.le hb)).trans ?_
    rw [one_div]
    exact (inv_le_comm₀ hr0 hp).mpr h.le

/-- Exact scalar estimate (2.6) for every positive Gaussian strength.
The integral is a genuine finite Lebesgue integral away from the focus. -/
theorem log_tail_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 1 →
      IntegrableOn (logTail c t) (Ici 2) ∧
      1 + (∫ r in Ici (2 : ℝ), logTail c t r) ≤
        C * (1 + |log (|1 - t|)| ^ (1 - 9 / 10 : ℝ)) := by
  refine ⟨11 + √(π / c), by positivity, fun t ht => ?_⟩
  let τ := |1 - t|
  have hp : 0 < τ := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have h₁ := (Critical.mass_integrable τ⁻¹).integrable_indicator measurableSet_Icc
  obtain ⟨h₂, he⟩ := gaussian_ray hc hp
  let G := fun r : ℝ => (Icc 2 τ⁻¹).indicator Critical.mass r +
    τ * exp (-c * τ ^ 2 * r ^ 2)
  have hi : Integrable G := h₁.add h₂
  have hG : 0 ≤ᵐ[volume] G := by
    refine ae_of_all _ fun r => add_nonneg (indicator_nonneg (fun u hu => ?_) r)
      (mul_nonneg hp.le (exp_pos _).le)
    have h := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hu.1
    have h' := zero_lt_one.trans h
    have hl := log_pos h
    unfold Critical.mass
    positivity
  have hm : Measurable (logTail c t) := by unfold logTail; fun_prop
  have hf : IntegrableOn (logTail c t) (Ici 2) := by
    refine hi.integrableOn.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (logTail_nonneg _ _ hr)]
    exact logTail_dom hc ht hr
  have h := (setIntegral_mono_on hf hi.integrableOn measurableSet_Ici
    (fun _ hr => logTail_dom hc ht hr)).trans (setIntegral_le_integral hi hG)
  unfold G at h
  rw [integral_add h₁ h₂, integral_indicator measurableSet_Icc, he] at h
  refine ⟨hf, ?_⟩
  have hL := Real.rpow_nonneg (abs_nonneg (log τ)) (1 - 9 / 10)
  change _ ≤ _ * (1 + |log τ| ^ (1 - 9 / 10 : ℝ))
  linarith only [h, core_integral τ, hL, mul_nonneg (Real.sqrt_nonneg (π / c)) hL]

end BoltzmannSoft
