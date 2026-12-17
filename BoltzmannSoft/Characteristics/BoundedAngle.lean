module

public import BoltzmannSoft.Angular.Caps
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Angular decay for an essentially bounded cutoff

The remark after `eq:gain` (2.9) in §2.5 uses the integrable endpoint
singularity `(1 - |μ|)^(-η/2)`. Theorem `endpoint_power` gives its
exact integral. This yields `mean_le_power` with the constant
`B / (1 - η/2)` for a cutoff with essential upper bound B.
Theorem `Kernel.b_ae_le` transfers this bound to the even part.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannSoft

/-- An essential upper bound on the supplied angular density also
bounds its even part. -/
theorem Kernel.b_ae_le {k : Kernel} {B : ℝ}
    (hb : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), k.angular.density μ ≤ B) :
    ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), k.b μ ≤ B := by
  rw [ae_restrict_iff' measurableSet_Icc] at hb ⊢
  filter_upwards [hb, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb]
    with μ hp hn hμ
  have hm : -μ ∈ Icc (-1 : ℝ) 1 := by
    exact ⟨neg_le_neg hμ.2, neg_le.mp (by simpa using hμ.1)⟩
  unfold Kernel.b
  linarith only [hp hμ, hn hm]

namespace AngularGain

/-- Integrability and exact mass of the two endpoint singularities.
The values at the poles do not affect the integral. -/
theorem endpoint_power {η : ℝ} (hη : η < 2) :
    IntegrableOn (fun μ : ℝ => (1 - |μ|) ^ (-(η / 2))) (Icc (-1 : ℝ) 1) ∧
    (∫ μ in Icc (-1 : ℝ) 1, (1 - |μ|) ^ (-(η / 2))) = 2 / (1 - η / 2) := by
  let s := -(η / 2)
  let F : ℝ → ℝ := fun μ => (1 - |μ|) ^ s
  have hs : -1 < s := by unfold s; linarith
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hs
  have hl : EqOn F (fun μ => (1 + μ) ^ s) (uIcc (-1 : ℝ) 0) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    intro μ hμ
    simp only [F, abs_of_nonpos hμ.2, sub_neg_eq_add]
  have hr : EqOn F (fun μ => (1 - μ) ^ s) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro μ hμ
    simp only [F, abs_of_nonneg hμ.1]
  have hil : IntervalIntegrable F volume (-1) 0 := by
    apply IntervalIntegrable.congr (hl.symm.mono uIoc_subset_uIcc)
    simpa using hi.comp_add_left 1
  have hir : IntervalIntegrable F volume 0 1 := by
    apply IntervalIntegrable.congr (hr.symm.mono uIoc_subset_uIcc)
    simpa using (hi.comp_sub_left 1).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (hil.trans hir), ?_⟩
  change (∫ μ in Icc (-1 : ℝ) 1, F μ) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals hil hir,
    intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hr,
    intervalIntegral.integral_comp_add_left (fun x => x ^ s),
    intervalIntegral.integral_comp_sub_left (fun x => x ^ s)]
  have hsp : 0 < s + 1 := by linarith
  simp only [add_neg_cancel, add_zero, sub_self, sub_zero, integral_rpow (Or.inl hs),
    Real.one_rpow, Real.zero_rpow hsp.ne']
  unfold s
  ring

/-- On interior cosines the cap is dominated by a product of powers
of the radial and angular variables. -/
theorem cap_le_power (k : Kernel) {η r μ : ℝ} (hη : 0 < η) (hp : η ≤ degree k)
    (hr : 0 < r) (hμ : μ ∈ Ioo (-1 : ℝ) 1) :
    cap k r μ ≤ (1 - |μ|) ^ (-(η / 2)) * r ^ (-η) := by
  have hm : 0 < 1 - |μ| := sub_pos.mpr (abs_lt.mpr hμ)
  have hx : 0 < (1 - |μ|) * r ^ 2 := by positivity
  rw [cap, max_eq_right hm.le]
  refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hx.le)
    (show -(degree k / 2) ≤ -(η / 2) by linarith)).trans ?_
  refine (Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_left zero_le_one)
    (neg_nonpos.mpr (half_pos hη).le)).trans_eq ?_
  rw [Real.mul_rpow hm.le (sq_nonneg _), ← Real.rpow_natCast_mul hr.le]
  congr 2
  push_cast
  ring

/-- The angular mean has polynomial decay for every η in the range
allowed by the radial profile and integrability at the poles. -/
theorem mean_le_power {k : Kernel} {B η r : ℝ}
    (hb : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), k.b μ ≤ B)
    (hη : 0 < η) (hp : η ≤ degree k) (hu : η < 2) (hr : 0 < r) :
    mean k r ≤ B / (1 - η / 2) * r ^ (-η) := by
  have hμ : ∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), μ ∈ Ioo (-1) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨hi, he⟩ := endpoint_power hu
  have h := norm_integral_le_of_norm_le (f := fun μ => k.b μ * cap k r μ)
    ((hi.const_mul B).mul_const (r ^ (-η))) (by
      filter_upwards [hμ, hb] with μ hμ' hb'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (k.b_nonneg _) (cap_nonneg _ _ _)),
        mul_assoc]
      exact mul_le_mul hb' (cap_le_power k hη hp hr hμ') (cap_nonneg k r μ)
        ((k.b_nonneg μ).trans hb'))
  rw [Real.norm_eq_abs, integral_mul_const, integral_const_mul, he] at h
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  ring

end AngularGain

end BoltzmannSoft
