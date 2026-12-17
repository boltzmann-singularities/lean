module

public import Landau.Threshold.Main
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic.FinCases

/-!
# Three-factor Hölder estimate for the free tail

Follow Remark 2 by optimising the Fourier bound separately for each
spatial section. The three integrable densities in velocity are the
section energy, the squared section seminorm and the exterior power.
Hölder's inequality applies to their powers 1−α, α/2 and α/2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace Landau.Threshold

variable {σ : ℝ} {F : Phase → ℝ}

/-- The third density in Hölder's inequality, before raising it to α/2. -/
def holderWeight (σ : ℝ) (v : Vel) : ℝ := ‖v‖ ^ ((-3 + 2 * alpha σ) * 2 / alpha σ)

/-- The condition σ > 2 gives exactly the strict decay needed for the third density. -/
theorem holderWeight_integrable (hσ : 2 < σ) :
    IntegrableOn (holderWeight σ) (exterior 1) :=
  (exterior_rpow ((power_lt_iff (by linarith : 3 / 2 < σ)).mpr hσ) zero_lt_one).1

/-- Apply Hölder to three densities with reciprocal exponents 1−a, a/2, a/2. -/
private theorem holder_three {μ : Measure Vel} {f g w : Vel → ℝ} {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hf : Integrable f μ) (hg : Integrable g μ)
    (hw : Integrable w μ) :
    (∫⁻ v, ENNReal.ofReal (f v) ^ (1 - a) * ENNReal.ofReal (g v) ^ (a / 2) *
      ENNReal.ofReal (w v) ^ (a / 2) ∂μ) < ⊤ := by
  let U : Fin 3 → Vel → ℝ≥0∞ :=
    ![fun v => ENNReal.ofReal (f v), fun v => ENNReal.ofReal (g v),
      fun v => ENNReal.ofReal (w v)]
  let p : Fin 3 → ℝ := ![1 - a, a / 2, a / 2]
  have hp : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
  have hq : 0 ≤ a / 2 := (half_pos ha.1).le
  have hm : ∀ i ∈ Finset.univ, AEMeasurable (U i) μ := by
    intro i _
    fin_cases i
    · exact hf.aemeasurable.ennreal_ofReal
    · exact hg.aemeasurable.ennreal_ofReal
    · exact hw.aemeasurable.ennreal_ofReal
  have hs : ∑ i, p i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - a + a / 2 + a / 2 = 1
    ring
  have hn : ∀ i ∈ Finset.univ, 0 ≤ p i := by
    intro i _
    fin_cases i
    · exact hp
    · exact hq
    · exact hq
  have h := ENNReal.lintegral_prod_norm_pow_le Finset.univ hm hs hn
  simp only [Fin.prod_univ_three] at h
  exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp hf.lintegral_lt_top.ne)
    (ENNReal.rpow_lt_top_of_nonneg hq hg.lintegral_lt_top.ne))
    (ENNReal.rpow_lt_top_of_nonneg hq hw.lintegral_lt_top.ne))

/-- The power from the kinetic energy cancels all but one inverse power of velocity. -/
private theorem velocity_identity {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (r ^ 2) ^ (1 - a) * (r ^ ((-3 + 2 * a) * 2 / a)) ^ (a / 2) = r⁻¹ := by
  rw [← Real.rpow_natCast_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
    ← Real.rpow_neg_one]
  congr 1
  push_cast
  field_simp
  ring

/-- The optimised section estimate, with the velocity factor distributed
among the three Hölder factors as in Remark 2. -/
theorem holder_section (hσ : 3 / 2 < σ) {v : Vel} (hv : v ∈ exterior 1)
    (hi : Integrable (spatial F v)) (hs : Integrable (homSquare σ (spatial F v))) :
    ENNReal.ofReal (‖v‖⁻¹) * sectionSup F v ≤ ENNReal.ofReal (lowFactor + highFactor σ) *
      (ENNReal.ofReal (energySection F v) ^ (1 - alpha σ) *
        ENNReal.ofReal (seminormSection σ F v ^ 2) ^ (alpha σ / 2) *
        ENNReal.ofReal (holderWeight σ v) ^ (alpha σ / 2)) := by
  have ha := alpha_mem hσ
  have hp := sub_nonneg.mpr ha.2.le
  have hq := (half_pos ha.1).le
  have hr : 0 < ‖v‖ := zero_lt_one.trans hv
  have hm := mass_nonneg (spatial F v)
  have hh := homogeneous_nonneg σ (spatial F v)
  have hc : 0 ≤ lowFactor + highFactor σ := by unfold lowFactor highFactor; positivity
  have he : 0 ≤ energySection F v := mul_nonneg (sq_nonneg _) hm
  have hw : 0 ≤ holderWeight σ v := Real.rpow_nonneg hr.le _
  have h := interpolation hσ hi hs
  rw [← sectionSup_eq] at h
  refine (mul_le_mul_right h (ENNReal.ofReal (‖v‖⁻¹))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg he hp, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hq,
    ENNReal.ofReal_rpow_of_nonneg hw hq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg he _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg he _) (Real.rpow_nonneg (sq_nonneg _) _)),
    ← ENNReal.ofReal_mul hc]
  congr 1
  unfold energySection seminormSection holderWeight
  rw [Real.mul_rpow (sq_nonneg _) hm, ← Real.rpow_natCast_mul hh,
    show ((2 : ℕ) : ℝ) * (alpha σ / 2) = alpha σ by push_cast; ring,
    ← velocity_identity hr ha.1]
  ring

/-- Finiteness in Remark 2 by sectionwise interpolation and three-factor
Hölder. The proof works for signed data with finite absolute energy. -/
theorem freeTail_lt_top_holder (hσ : 2 < σ) (he : Integrable (energyDensity F))
    (hs : Integrable (sobolevDensity σ F)) : freeTail F < ⊤ := by
  have hσ' : 3 / 2 < σ := by linarith
  have hh := holder_three (alpha_mem hσ') (energy_sections he).1.integrableOn
    (seminorm_sections hs).1.integrable_sq.integrableOn (holderWeight_integrable hσ)
  have hc := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := lowFactor + highFactor σ)) hh
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hc
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hc
  filter_upwards [self_mem_ae_restrict (measurableSet_exterior 1),
    ae_restrict_of_ae (integrable_spatial_ae he), ae_restrict_of_ae hs.prod_left_ae]
    with v hv hi hf
  exact holder_section hσ' hv hi hf

end Landau.Threshold
