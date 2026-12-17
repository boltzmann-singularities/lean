module

public import Boltzmann.Radial.Rate
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The radial integral below the focusing scale

In §2, `eq:radial` (2.4), the lower limit is fixed while the upper limit
`T = 1 / u` goes to infinity. In `radialWeight_comparison` it suffices
to keep the interval `(√T, T]` for the lower bound. On this interval
`log R ≥ (log T) / 2`, even at the borderline exponent `a = 0`.
The result `integrableOn_radialWeight_iff` treats the error terms with
derivatives on the slow factor.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Filter Set Real MeasureTheory
open scoped Topology

/-- The radial weight, with the Euclidean radial Jacobian included. -/
def radialWeight (a : ℝ) (n : ℕ) (R : ℝ) : ℝ := R ^ (a - 1) * log R ^ n

/-- Nonnegativity on the tail where we use the radial estimates. -/
theorem radialWeight_nonneg (a : ℝ) (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ radialWeight a n R :=
  mul_nonneg (rpow_nonneg (zero_le_one.trans hR) _) (pow_nonneg (log_nonneg hR) _)

/-- The weight is a Borel function. -/
theorem measurable_radialWeight (a : ℝ) (n : ℕ) : Measurable (radialWeight a n) := by
  unfold radialWeight
  fun_prop

/-- On a bounded interval away from zero every one of the radial powers is integrable. -/
theorem integrableOn_radialWeight_Ioc (a : ℝ) (n : ℕ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (T : ℝ) : IntegrableOn (radialWeight a n) (Ioc R₀ T) := by
  have hc : ContinuousOn (radialWeight a n) (Icc R₀ T) := by
    intro R hR
    have h : R ≠ 0 := (hR₀.trans_le hR.1).ne'
    exact ((continuousAt_rpow_const R (a - 1) (.inl h)).mul
      ((continuousAt_log h).pow n)).continuousWithinAt
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Exact test for convergence of the radial weight at infinity. -/
theorem integrableOn_radialWeight_iff {a R₀ : ℝ} (hR₀ : 1 ≤ R₀) (n : ℕ) :
    IntegrableOn (radialWeight a n) (Ioi R₀) ↔ a < 0 := by
  constructor
  · intro h
    let T := max R₀ (exp 1)
    have hT := le_max_left R₀ (exp 1)
    have hT0 : 0 < T := zero_lt_one.trans_le (hR₀.trans hT)
    have hi : IntegrableOn (fun R : ℝ => R ^ (a - 1)) (Ioi T) := by
      apply (h.mono_set (Ioi_subset_Ioi hT)).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
      have hR0 := hT0.trans hR
      have hl : 1 ≤ log R := by
        have ht : exp 1 ≤ R := (le_max_right R₀ (exp 1)).trans hR.le
        simpa only [log_exp] using log_le_log (exp_pos 1) ht
      rw [Real.norm_of_nonneg (rpow_nonneg hR0.le _)]
      exact le_mul_of_one_le_right (rpow_nonneg hR0.le _) (one_le_pow₀ hl)
    linarith [(integrableOn_Ioi_rpow_iff hT0).mp hi]
  · intro ha
    obtain ⟨C, _, hC⟩ := exists_log_pow_le (show 0 < -a / 2 by linarith) n
    have hi := integrableOn_Ioi_rpow_of_lt (show a / 2 - 1 < -1 by linarith)
      (zero_lt_one.trans_le hR₀)
    apply (hi.const_mul C).mono' (measurable_radialWeight a n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
    have hR1 : 1 ≤ R := hR₀.trans hR.le
    have hR0 := zero_lt_one.trans_le hR1
    rw [Real.norm_of_nonneg (radialWeight_nonneg a n hR1)]
    calc
      radialWeight a n R ≤ R ^ (a - 1) * (C * R ^ (-a / 2)) :=
        mul_le_mul_of_nonneg_left (hC hR1) (rpow_nonneg hR0.le _)
      _ = C * R ^ (a / 2 - 1) := by
        rw [mul_left_comm, ← rpow_add hR0]
        ring_nf

/-- The terms with at least one time derivative on the slow particle are integrable
at infinity since the exponent loses at least one full power. -/
theorem integrableOn_slow_error {a p R₀ : ℝ} (ha : a < 1) (hp : 1 ≤ p)
    (hR₀ : 1 ≤ R₀) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    IntegrableOn (fun R : ℝ => R ^ (a - 1 - min (i : ℝ) p) * log R ^ n) (Ioi R₀) := by
  have h : (1 : ℝ) ≤ min (i : ℝ) p := le_min (by exact_mod_cast hi) hp
  rw [show a - 1 - min (i : ℝ) p = a - min (i : ℝ) p - 1 by ring]
  exact (integrableOn_radialWeight_iff hR₀ n).2 (by linarith)

private theorem power_integrable_Ioc {x : ℝ} (hx : 0 < x) (T a : ℝ) :
    IntegrableOn (fun R : ℝ => R ^ a) (Ioc x T) := by
  have hc : ContinuousOn (fun R : ℝ => R ^ a) (Icc x T) := fun R hR =>
    (continuousAt_rpow_const R a (.inl (hx.trans_le hR.1).ne')).continuousWithinAt
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integral_power_pos {a x T : ℝ} (ha : 0 < a) (hx : x ≤ T) :
    (∫ R in Ioc x T, R ^ (a - 1)) = (T ^ a - x ^ a) / a := by
  rw [← intervalIntegral.integral_of_le hx, integral_rpow (.inl (by linarith)), sub_add_cancel]

private theorem integral_power_zero {x T : ℝ} (hx : 0 < x) (h : x ≤ T) :
    (∫ R in Ioc x T, R ^ ((0 : ℝ) - 1)) = log T - log x := by
  simp only [zero_sub, rpow_neg_one]
  rw [← intervalIntegral.integral_of_le h, integral_inv_of_pos hx (hx.trans_le h),
    log_div (hx.trans_le h).ne' hx.ne']

/-- Growth of the primitive without the angular logarithm. -/
private def radialScale (a T : ℝ) : ℝ := if 0 < a then T ^ a else log T

private theorem radialScale_rate (a : ℝ) (n : ℕ) (u : ℝ) :
    rate a n u = log (1 / u) ^ n * radialScale a (1 / u) := by
  simp only [rate, radialScale, one_div, rpow_neg_eq_inv_rpow]

private theorem radialPower_bounds {a R₀ : ℝ} (ha : 0 ≤ a) (hR₀ : 1 ≤ R₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      c * radialScale a T ≤ (∫ R in Ioc (√T) T, R ^ (a - 1)) ∧
      (∫ R in Ioc R₀ T, R ^ (a - 1)) ≤ C * radialScale a T := by
  have h0 := zero_lt_one.trans_le hR₀
  rcases ha.eq_or_lt with h | h
  · subst a
    refine ⟨1 / 2, 1, by norm_num, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop R₀] with T hT
    have ht := h0.trans_le hT
    have hst := sqrt_le_self_iff.2 (.inr (hR₀.trans hT))
    rw [integral_power_zero (sqrt_pos.2 ht) hst, integral_power_zero h0 hT, log_sqrt ht.le]
    simp only [radialScale, lt_self_iff_false, ↓reduceIte]
    constructor <;> linarith [log_nonneg hR₀]
  · refine ⟨1 / (2 * a), 1 / a, by positivity, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop R₀,
      ((tendsto_rpow_atTop h).comp tendsto_sqrt_atTop).eventually
        (eventually_ge_atTop 2)] with T hT hs
    have ht := h0.trans_le hT
    have hst := sqrt_le_self_iff.2 (.inr (hR₀.trans hT))
    change 2 ≤ (√T) ^ a at hs
    have hs' : (√T) ^ a * (√T) ^ a = T ^ a := by
      rw [← Real.mul_rpow (sqrt_nonneg _) (sqrt_nonneg _), mul_self_sqrt ht.le]
    rw [integral_power_pos h hst, integral_power_pos h hT]
    simp only [radialScale, h, ↓reduceIte]
    constructor
    · rw [le_div_iff₀ h, show 1 / (2 * a) * T ^ a * a = T ^ a / 2 by field_simp]
      nlinarith
    · rw [div_le_iff₀ h, show 1 / a * T ^ a * a = T ^ a by field_simp]
      exact sub_le_self _ (rpow_nonneg h0.le _)

private theorem radialWeight_core_bounds {a R₀ T : ℝ} (hR₀ : 1 ≤ R₀)
    (hT : 1 ≤ T) (hs : R₀ ≤ √T) (n : ℕ) :
    (∫ R in Ioc (√T) T, R ^ (a - 1)) * (log T / 2) ^ n ≤
        (∫ R in Ioc R₀ T, radialWeight a n R) ∧
    (∫ R in Ioc R₀ T, radialWeight a n R) ≤
        (∫ R in Ioc R₀ T, R ^ (a - 1)) * log T ^ n := by
  have h0 := zero_lt_one.trans_le hR₀
  have hs0 := h0.trans_le hs
  have hT0 := zero_lt_one.trans_le hT
  have hi := integrableOn_radialWeight_Ioc a n h0 T
  constructor
  · have hsub := Ioc_subset_Ioc_left (b := T) hs
    rw [← integral_mul_const]
    refine le_trans ?_ (setIntegral_mono_set hi ?_ (Eventually.of_forall hsub))
    · apply setIntegral_mono_on ((power_integrable_Ioc hs0 T (a - 1)).mul_const _)
        (hi.mono_set hsub) measurableSet_Ioc
      intro R hR
      have h := log_le_log hs0 hR.1.le
      rw [log_sqrt hT0.le] at h
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (log_nonneg hT) zero_le_two) h n)
        (rpow_nonneg (hs0.trans hR.1).le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with R hR
      exact radialWeight_nonneg a n (hR₀.trans hR.1.le)
  · rw [← integral_mul_const]
    apply setIntegral_mono_on hi ((power_integrable_Ioc h0 T (a - 1)).mul_const _)
      measurableSet_Ioc
    intro R hR
    have hR0 := h0.trans hR.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (hR₀.trans hR.1.le))
      (log_le_log hR0 hR.2) n) (rpow_nonneg hR0.le _)

/-- The second comparison in `eq:radial`. Both the limiting logarithm and arbitrary
extra logarithmic powers are included, with constants independent of `u`. -/
theorem radialWeight_comparison {a R₀ : ℝ} (ha : 0 ≤ a) (hR₀ : 1 ≤ R₀) (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      c * rate a n u ≤ (∫ R in Ioc R₀ (1 / u), radialWeight a n R) ∧
      (∫ R in Ioc R₀ (1 / u), radialWeight a n R) ≤ C * rate a n u := by
  obtain ⟨c, C, hc, hC, h⟩ := radialPower_bounds ha hR₀
  refine ⟨c / 2 ^ n, C, by positivity, hC, ?_⟩
  filter_upwards [tendsto_one_div_nhdsGT_zero.eventually h,
    tendsto_one_div_nhdsGT_zero.eventually (eventually_ge_atTop 1),
    (tendsto_sqrt_atTop.comp tendsto_one_div_nhdsGT_zero).eventually
      (eventually_ge_atTop R₀)] with u hu hT hs
  obtain ⟨hl, hr⟩ := radialWeight_core_bounds (a := a) hR₀ hT hs n
  have hlog := log_nonneg hT
  rw [radialScale_rate]
  constructor
  · refine le_trans ?_ hl
    have H := mul_le_mul_of_nonneg_right hu.1 (pow_nonneg (div_nonneg hlog zero_le_two) n)
    refine le_trans ?_ H
    exact le_of_eq (by rw [div_pow]; ring)
  · refine hr.trans ?_
    exact (mul_le_mul_of_nonneg_right hu.2 (pow_nonneg hlog n)).trans_eq (by ring)

end Boltzmann
