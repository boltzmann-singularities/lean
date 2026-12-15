module

public import BoltzmannBlowup.Data.Exclusion
public import BoltzmannBlowup.Singularity.Density
public import BoltzmannBlowup.Mild.Map
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Comparison with higher velocity weights

In §1.3 the critical supremum of the solution has small time integral,
while every higher velocity weight makes the initial norm infinite.
`datum_supercritical_supremum` passes from the maximising line of (1.2),
`eq:datum`, to the essential supremum using continuity.
`IsMildFixedPoint.critical_supremum_integral` bounds the time integral
by twice the amplitude using (2.6), `eq:bounds`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- The extended essential supremum over phase space with a velocity
weight of order `p`. -/
def velocitySup (p : ℝ) (g : Vel → Vel → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun z : Vel × Vel => bracket z.2 ^ p * g z.1 z.2) ∞ (volume.prod volume)

/-- At every strictly higher exponent the initial weighted essential
supremum is infinite. Continuity turns an almost everywhere bound into
a pointwise bound, which fails on the line `x = -v`. -/
theorem datum_supercritical_supremum (k : Kernel) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    velocitySup (degree k + η) (datum k d) = ∞ := by
  let g := fun z : Vel × Vel => bracket z.2 ^ (degree k + η) * datum k d z.1 z.2
  have hg : Continuous g :=
    ((bracket_contDiff.continuous.comp continuous_snd).rpow_const
      (fun z => Or.inl (bracket_pos z.2).ne')).mul (datum_smooth k d).continuous
  let μ : Measure (Vel × Vel) := volume.prod volume
  let C := eLpNormEssSup g μ
  change eLpNorm g ∞ μ = ∞
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  by_contra hC
  have ha : ∀ᵐ z ∂μ, ‖g z‖ ≤ C.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with z hz
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hC hz
  have hb (z : Vel × Vel) : ‖g z‖ ≤ C.toReal :=
    (isClosed_le hg.norm continuous_const).closure_subset (Measure.dense_of_ae ha z)
  have ht := datum_weighted_tendsto k hd (μ := 0) (ν := degree k + η) (by linarith)
  obtain ⟨v,hv⟩ := (ht.eventually (eventually_gt_atTop C.toReal)).exists
  simp only [Real.rpow_zero, one_mul] at hv
  exact hv.not_ge ((Real.le_norm_self _).trans (hb (-v,v)))

private theorem measurable_critical_joint {k : Kernel} {R : ℝ} {f : Gas} (hf : GasBall k R f) :
    Measurable (fun z : ℝ × Vel × Vel => bracket z.2.2 ^ degree k * f z.1 z.2.1 z.2.2) :=
  (((bracket_contDiff.continuous.comp (continuous_snd.comp continuous_snd)).rpow_const
    (fun z => Or.inl (bracket_pos z.2.2).ne')).measurable).mul hf.1

/-- Measurability of the supremum in time follows by measuring the
phase sections of each superlevel set of the jointly Borel field. -/
theorem GasBall.critical_supremum_measurable {k : Kernel} {R : ℝ} {f : Gas}
    (hf : GasBall k R f) : Measurable (fun t => velocitySup (degree k) (f t)) := by
  let F := fun z : ℝ × Vel × Vel => bracket z.2.2 ^ degree k * f z.1 z.2.1 z.2.2
  let μ : Measure (Vel × Vel) := volume.prod volume
  have hm : Measurable F := measurable_critical_joint hf
  refine measurable_of_Iic fun c => ?_
  let A := {z | ¬ ‖F z‖ₑ ≤ c}
  have hA : MeasurableSet A := (measurableSet_le hm.eNorm measurable_const).compl
  have he : (fun t => velocitySup (degree k) (f t)) ⁻¹' Iic c =
      {t | μ (Prod.mk t ⁻¹' A) = 0} := by
    ext t
    have ht : Measurable (fun z => F (t,z)) := hm.comp measurable_prodMk_left
    change eLpNorm (fun z => F (t,z)) ∞ μ ≤ c ↔ μ {z | ¬ ‖F (t,z)‖ₑ ≤ c} = 0
    rw [eLpNorm_exponent_top ht.aestronglyMeasurable, ← ae_iff]
    exact ⟨fun h => (ae_le_eLpNormEssSup (f := fun z => F (t,z))).mono
      (fun _ hz => hz.trans h), eLpNormEssSup_le_of_ae_eNorm_bound⟩
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hA) measurable_const

/-- Discarding the Gaussian and logarithm in (2.6) gives the critical
weighted supremum bound on every time slice. -/
theorem GasBall.critical_supremum_le {k : Kernel} {R : ℝ} {f : Gas}
    (hf : GasBall k R f) (t : ℝ) :
    velocitySup (degree k) (f t) ≤ ENNReal.ofReal R := by
  let F := fun z : ℝ × Vel × Vel => bracket z.2.2 ^ degree k * f z.1 z.2.1 z.2.2
  have hm : Measurable F := measurable_critical_joint hf
  have ht : Measurable (fun z => F (t,z)) := hm.comp measurable_prodMk_left
  change eLpNorm (fun z => F (t,z)) ∞ (volume.prod volume) ≤ ENNReal.ofReal R
  rw [eLpNorm_exponent_top ht.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun ⟨x,v⟩ => ?_)
  change ‖bracket v ^ degree k * f t x v‖ ≤ R
  have hv := Real.rpow_pos_of_pos (bracket_pos v) (degree k)
  have hw := (envelope_le_profile k t x v).trans (hard_profile_le k v)
  rw [Real.norm_of_nonneg (mul_nonneg hv.le (hf.nonneg t x v))]
  refine (mul_le_mul_of_nonneg_left (hf.le t x v) hv.le).trans ?_
  rw [mul_left_comm]
  refine mul_le_of_le_one_right hf.radius_nonneg ?_
  exact (mul_le_mul_of_nonneg_left hw hv.le).trans_eq (by rw [mul_one_div, div_self hv.ne'])

/-- The critical supremum in §1.3 is time integrable, with integral
bounded by twice the amplitude of the datum. -/
theorem IsMildFixedPoint.critical_supremum_integral {k : Kernel} {d : ℝ} {f : Gas}
    (hf : IsMildFixedPoint k d f) :
    IntegrableOn (fun t => (velocitySup (degree k) (f t)).toReal) (Icc (0 : ℝ) 1) ∧
      (∫ t in Icc (0 : ℝ) 1, (velocitySup (degree k) (f t)).toReal) ≤ 2 * d := by
  have hb (t : ℝ) : (velocitySup (degree k) (f t)).toReal ≤ 2 * d := by
    simpa only [ENNReal.toReal_ofReal hf.1.radius_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf.1.critical_supremum_le t)
  have hi : Integrable (fun _ : ℝ => 2 * d) (volume.restrict (Icc 0 1)) :=
    integrable_const _
  have h := hi.mono' hf.1.critical_supremum_measurable.ennreal_toReal.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hb t)
  refine ⟨h, (integral_mono h hi hb).trans_eq ?_⟩
  rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

end BoltzmannBlowup
