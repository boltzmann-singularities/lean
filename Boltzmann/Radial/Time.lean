module

public import Boltzmann.Radial.Rate
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time integration and the sharp power threshold

After `eq:radial` (2.4) in §2 the manuscript integrates `eq:blow` to obtain
the modulus of continuity at the focus. The estimates
`integral_rate_comparison` and `memLp_rate_iff` treat the time variable
directly. They cover every real `q > 0` and any number of logarithmic
factors. In particular the equality `q a = 1` is excluded.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Filter Set Real MeasureTheory
open scoped Topology

/-- On any time interval starting at zero, the `L^q` threshold for the rate is
strict, including the logarithmic endpoint. -/
theorem memLp_rate_iff_Ioo {a q t : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (ht : 0 < t)
    (ht1 : t ≤ 1) (n : ℕ) :
    MemLp (rate a n) (ENNReal.ofReal q) (volume.restrict (Ioo 0 t)) ↔ q * a < 1 := by
  rw [← integrable_norm_rpow_iff (measurable_rate a n).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.2 hq) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
  change IntegrableOn (fun u => ‖rate a n u‖ ^ q) (Ioo 0 t) ↔ _
  constructor
  · intro h
    let T := min t (1 / exp 1)
    have hT : 0 < T := lt_min ht (one_div_pos.mpr (exp_pos 1))
    have hsub : Ioo 0 T ⊆ Ioo 0 t := Ioo_subset_Ioo le_rfl (min_le_left _ _)
    have hi : IntegrableOn (fun u : ℝ => u ^ (-a * q)) (Ioo 0 T) := by
      apply (h.mono_set hsub).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsmall : u ≤ 1 / exp 1 := hu.2.le.trans (min_le_right _ _)
      have hl : 1 ≤ log (1 / u) := by
        have he := one_div_le_one_div_of_le hu.1 hsmall
        simpa only [one_div_one_div, log_exp] using
          log_le_log (one_div_pos.mpr (one_div_pos.mpr (exp_pos 1))) he
      rw [Real.norm_of_nonneg (rpow_nonneg hu.1.le _), rpow_mul hu.1.le]
      apply rpow_le_rpow (rpow_nonneg hu.1.le _) _ hq.le
      rw [Real.norm_of_nonneg (rate_nonneg a n hu.1 ((hsub hu).2.le.trans ht1)),
        rate_eq_log_pow_mul ha]
      exact le_mul_of_one_le_left (rpow_nonneg hu.1.le _) (one_le_pow₀ hl)
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mp hi
    linarith
  · intro h
    obtain ⟨b, hab, hb⟩ := exists_between ((lt_div_iff₀ hq).2 (show a * q < 1 by linarith))
    have hb' := (lt_div_iff₀ hq).1 hb
    obtain ⟨C, hC, hbound⟩ := exists_rate_le_rpow ha hab n
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).2 (show -1 < -b * q by linarith)
    apply (hi.const_mul (C ^ q)).mono'
      (((measurable_rate a n).norm.pow_const q).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu1 := hu.2.le.trans ht1
    rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (rate_nonneg a n hu.1 hu1)]
    have hpow := rpow_le_rpow (rate_nonneg a n hu.1 hu1) (hbound hu.1 hu1) hq.le
    rwa [mul_rpow hC.le (rpow_nonneg hu.1.le _), ← rpow_mul hu.1.le] at hpow

/-- The sharp `L^q(0,1)` criterion for the singular rate. -/
theorem memLp_rate_iff {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (n : ℕ) :
    MemLp (rate a n) (ENNReal.ofReal q) (volume.restrict (Ioo 0 1)) ↔ q * a < 1 :=
  memLp_rate_iff_Ioo ha hq zero_lt_one le_rfl n

/-- Every rate in the parameter range of the paper is integrable in time. -/
theorem integrableOn_rate {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    IntegrableOn (rate a n) (Ioc 0 1) := by
  apply (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
  have h := (memLp_rate_iff ha zero_lt_one n).2 (by simpa)
  rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at h

private theorem integral_rate_power {u b C : ℝ} (hu : 0 < u) (hb : b < 1) :
    (∫ h in Ioc 0 u, C * u ^ b * h ^ (-b)) = C / (1 - b) * u := by
  have h : -b + 1 ≠ 0 := by linarith
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hu.le,
    integral_rpow (.inl (by linarith)), zero_rpow h, sub_zero, ← mul_div_assoc,
    mul_assoc, ← rpow_add hu, show b + (-b + 1) = 1 by ring, rpow_one]
  rw [show -b + 1 = 1 - b by ring]
  ring

/-- The time primitive has the same rate multiplied by the remaining time.
Monotonicity gives the lower constant one. -/
theorem integral_rate_comparison {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u * rate a n u ≤ (∫ h in Ioc 0 u, rate a n h) ∧
      (∫ h in Ioc 0 u, rate a n h) ≤ C * (u * rate a n u) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha1
  obtain ⟨C, hC, h⟩ := exists_rate_ratio_bound ha hab n
  have hb1 := sub_pos.mpr hb
  refine ⟨C / (1 - b), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    tendsto_log_one_div_nhdsGT_zero.eventually (eventually_ge_atTop 1)] with u hu hl
  have hsub : Ioc 0 u ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hu.2
  have hi := (integrableOn_rate ha ha1 n).mono_set hsub
  constructor
  · calc
      _ = (∫ _h in Ioc (0 : ℝ) u, rate a n u) := by
        rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hu.1.le, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) hi measurableSet_Ioc
        fun _ hx => rate_antitoneOn ha n (hsub hx) hu hx.2
  · have hp : IntegrableOn (fun x : ℝ => x ^ (-b)) (Ioc 0 u) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hu.1).2 (by linarith))
    calc
      _ ≤ (∫ x in Ioc 0 u, C * rate a n u * u ^ b * x ^ (-b)) := by
        apply setIntegral_mono_on hi (hp.const_mul _) measurableSet_Ioc
        intro x hx
        have h' := h hx.1 hx.2 hl
        rwa [div_rpow hu.1.le hx.1.le, div_eq_mul_inv, ← rpow_neg hx.1.le, ← mul_assoc] at h'
      _ = _ := by
        rw [integral_rate_power hu.1 hb]
        ring

end Boltzmann
