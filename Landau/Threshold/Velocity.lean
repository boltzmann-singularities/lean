module

public import Landau.Threshold.Sections

/-!
# Velocity integration and the exponent two

Use splitting radius a = b|v| for arbitrary b > 0. After division by |v|
the low-frequency term contains precisely the kinetic energy density,
and the high-frequency term has factor |v|^(1/2−σ) times the section
seminorm. Its square has exponent 1−2σ, exactly the power in the Hölder
calculation in `rem:threshold`. Optimising in b after integration recovers
the multiplicative estimate in terms of the two global norms.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace Landau.Threshold

/-- The multiplier left on the high-frequency contribution after velocity weighting. -/
def velocityWeight (σ : ℝ) (v : Vel) : ℝ := ‖v‖ ^ (1 / 2 - σ)

/-- The L² norm of the velocity multiplier on the exterior of the unit ball. -/
def velocityFactor (σ : ℝ) : ℝ := √(4 * π / (2 * σ - 4))

/-- Real-valued integrand of the threshold estimate. Finiteness of the
essential supremum is proved separately wherever this representative is used. -/
def weightedSection (F : Phase → ℝ) (v : Vel) : ℝ := ‖v‖⁻¹ * (sectionSup F v).toReal

variable {σ b : ℝ} {F : Phase → ℝ}

/-- The critical exponent on the velocity integral is strictly below −3. -/
theorem velocity_square (hσ : 2 < σ) :
    MemLp (velocityWeight σ) 2 (volume.restrict (exterior 1)) ∧
      √(∫ v in exterior 1, velocityWeight σ v ^ 2) = velocityFactor σ := by
  obtain ⟨hi, he⟩ := exterior_square (show 3 / 2 < σ - 1 / 2 by linarith) zero_lt_one
  rw [show -(σ - 1 / 2) = 1 / 2 - σ by ring] at hi he
  rw [show 2 * (σ - 1 / 2) - 3 = 2 * σ - 4 by ring, Real.one_rpow, mul_one] at he
  exact ⟨(memLp_two_iff_integrable_sq
    (measurable_norm.pow_const _).aestronglyMeasurable).2 hi, he⟩

/-- The remaining high-frequency contribution satisfies Cauchy–Schwarz
against the spatial seminorm. -/
theorem velocity_bound (hσ : 2 < σ) (hs : Integrable (sobolevDensity σ F)) :
    IntegrableOn (fun v => velocityWeight σ v * seminormSection σ F v) (exterior 1) ∧
      (∫ v in exterior 1, velocityWeight σ v * seminormSection σ F v) ≤
        velocityFactor σ * seminorm σ F := by
  obtain ⟨hu, hu'⟩ := velocity_square hσ
  obtain ⟨hw, hw'⟩ := seminorm_sections hs
  have h := cauchy hu (hw.restrict _) (fun v => Real.rpow_nonneg (norm_nonneg v) _)
    (fun _ => Real.sqrt_nonneg _)
  refine ⟨hu.integrable_mul (hw.restrict _), h.trans ?_⟩
  rw [← hu', ← hw']
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral hw.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _))) (Real.sqrt_nonneg _)

/-- Pointwise estimate at the velocity-dependent splitting radius. -/
theorem scaled_section (hσ : 2 < σ) (hb : 0 < b) {v : Vel} (hv : v ∈ exterior 1)
    (hi : Integrable (spatial F v)) (hs : Integrable (homSquare σ (spatial F v))) :
    sectionSup F v < ⊤ ∧ weightedSection F v ≤
      lowFactor * b ^ 3 * energySection F v +
        highFactor σ * b ^ (3 / 2 - σ) * (velocityWeight σ v * seminormSection σ F v) := by
  have hv' : 0 < ‖v‖ := zero_lt_one.trans hv
  have h := split_essSup (by linarith : 3 / 2 < σ) (mul_pos hb hv') hi hs
  rw [← sectionSup_eq] at h
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hm := mass_nonneg (spatial F v)
  have hh' := homogeneous_nonneg σ (spatial F v)
  have hl : 0 ≤ lowFactor := by unfold lowFactor; positivity
  have hu : 0 ≤ highFactor σ := Real.sqrt_nonneg _
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,
    (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hv'.le)).trans_eq ?_⟩
  unfold energySection velocityWeight seminormSection
  have hr : ‖v‖ ^ (3 / 2 - σ) = ‖v‖ ^ (1 / 2 - σ) * ‖v‖ := by
    rw [← Real.rpow_add_one hv'.ne', show 1 / 2 - σ + 1 = 3 / 2 - σ by ring]
  rw [Real.mul_rpow hb.le hv'.le, hr, mul_pow]
  field_simp

/-- The essential-supremum integrand is nonnegative. -/
theorem weightedSection_nonneg (F : Phase → ℝ) (v : Vel) : 0 ≤ weightedSection F v :=
  mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ENNReal.toReal_nonneg

/-- Integrate the two contributions before choosing the remaining free scale. -/
theorem scaled_integral (hσ : 2 < σ) (hb : 0 < b)
    (he : Integrable (energyDensity F)) (hs : Integrable (sobolevDensity σ F)) :
    (∀ᵐ v ∂volume.restrict (exterior 1), sectionSup F v < ⊤) ∧
    IntegrableOn (weightedSection F) (exterior 1) ∧
    (∫ v in exterior 1, weightedSection F v) ≤
      lowFactor * b ^ 3 * energy F +
        highFactor σ * b ^ (3 / 2 - σ) * (velocityFactor σ * seminorm σ F) := by
  let L := lowFactor * b ^ 3
  let H := highFactor σ * b ^ (3 / 2 - σ)
  let u v := L * energySection F v
  let w v := H * (velocityWeight σ v * seminormSection σ F v)
  have hp : ∀ᵐ v ∂volume.restrict (exterior 1),
      sectionSup F v < ⊤ ∧ weightedSection F v ≤ u v + w v := by
    filter_upwards [self_mem_ae_restrict (measurableSet_exterior 1),
      ae_restrict_of_ae (integrable_spatial_ae he), ae_restrict_of_ae hs.prod_left_ae]
      with v hv hi hf
    exact scaled_section hσ hb hv hi hf
  obtain ⟨hE, hE'⟩ := energy_sections he
  obtain ⟨hS, hS'⟩ := velocity_bound hσ hs
  have hu : Integrable u (volume.restrict (exterior 1)) := (hE.const_mul L).integrableOn
  have hw : Integrable w (volume.restrict (exterior 1)) := hS.integrable.const_mul H
  have hm : AEMeasurable (weightedSection F) :=
    measurable_norm.inv.aemeasurable.mul
      (aemeasurable_sectionSup (aemeasurable_of_energy he)).ennreal_toReal
  have hi : IntegrableOn (weightedSection F) (exterior 1) := by
    refine (hu.add hw).mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [hp] with v hv
    rw [Real.norm_of_nonneg (weightedSection_nonneg _ _)]
    exact hv.2
  refine ⟨hp.mono (fun _ h => h.1), hi,
    (integral_mono_ae hi.integrable (hu.add hw) (hp.mono (fun _ h => h.2))).trans ?_⟩
  simp only [Pi.add_def, integral_add hu hw]
  unfold u w
  rw [integral_const_mul, integral_const_mul]
  have hL : 0 ≤ L := by unfold L lowFactor; positivity
  have hH : 0 ≤ H := by unfold H highFactor; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hE (ae_of_all _
    fun v => mul_nonneg (sq_nonneg _) (mass_nonneg (spatial F v)))).trans_eq hE') hL)
    (mul_le_mul_of_nonneg_left hS' hH)

/-- The quantitative velocity integral estimate with the exponents of the remark. -/
theorem integral_bound (hσ : 2 < σ) (he : Integrable (energyDensity F))
    (hs : Integrable (sobolevDensity σ F)) :
    (∫ v in exterior 1, weightedSection F v) ≤ (lowFactor + highFactor σ) *
      energy F ^ (1 - alpha σ) * (velocityFactor σ * seminorm σ F) ^ alpha σ :=
  balance (by linarith : 3 / 2 < σ) (by unfold lowFactor; positivity) (Real.sqrt_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun _ hb => (scaled_integral hσ hb he hs).2.2)

end Landau.Threshold
