module

public import BoltzmannBlowup.Fluid.LerayFlight.Acoustic

/-!
# Product of a time function with its primitive

The acoustic system in Remark 4 (`sec:conclude`) has only weak
time regularity. Splitting a square into two triangles gives the
needed integration by parts formula for any integrable function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

variable {a b c : ℝ} {f : ℝ → ℝ}

/-- Add adjacent closed interval integrals for Lebesgue measure. -/
theorem join_intervals (h : IntegrableOn f (Icc a c)) (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ t in Icc a b, f t) + (∫ t in Icc b c, f t) = ∫ t in Icc a c, f t := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (h.mono_set (Icc_subset_Icc le_rfl hbc))
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
    (h.mono_set (Icc_subset_Icc hab le_rfl))
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (hab.trans hbc)]
  exact intervalIntegral.integral_add_adjacent_intervals hi hj

/-- The integral of a function times its primitive is half the square of
the integral. The right endpoint of an inner interval is immaterial. -/
theorem primitive_product (hi : IntegrableOn f (Icc a b)) :
    IntegrableOn (fun t => (∫ r in Icc a t, f r) * f t) (Icc a b) ∧
      (∫ t in Icc a b, (∫ r in Icc a t, f r) * f t) = (∫ r in Icc a b, f r)^2 / 2 := by
  let μ := volume.restrict (Icc a b)
  let S := {p : ℝ × ℝ | p.1 ≤ p.2}
  let g (p : ℝ × ℝ) := f p.1 * f p.2
  have hs : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have h : Integrable g (μ.prod μ) := hi.integrable.mul_prod hi.integrable
  have h₁ := h.indicator hs
  have h₂ := h.indicator hs.compl
  have he : (fun t => ∫ r, S.indicator g (r,t) ∂μ) =ᵐ[μ]
      (fun t => (∫ r in Icc a t, f r) * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : (fun r => S.indicator g (r,t)) =
        (Iic t).indicator (fun r => f r * f t) := by
      ext r
      simp only [S,g,indicator,mem_Iic,mem_ofPred_eq]
    have hi' : Iic t ∩ Icc a b = Icc a t := by
      ext r
      simp only [mem_inter_iff,mem_Iic,mem_Icc]
      exact ⟨fun h' => ⟨h'.2.1,h'.1⟩, fun h' => ⟨h'.2,h'.1,h'.2.trans ht.2⟩⟩
    rw [heq,integral_indicator measurableSet_Iic]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic,hi',integral_mul_const]
  have he' : (fun t => ∫ r, Sᶜ.indicator g (t,r) ∂μ) =ᵐ[μ]
      (fun t => (∫ r in Icc a t, f r) * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : (fun r => Sᶜ.indicator g (t,r)) =
        (Iio t).indicator (fun r => f r * f t) := by
      ext r
      simp only [S,g,indicator,mem_compl_iff,mem_Iio,mem_ofPred_eq,not_le,mul_comm]
    have hi' : Iio t ∩ Icc a b = Ico a t := by
      ext r
      simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
      exact ⟨fun h' => ⟨h'.2.1,h'.1⟩, fun h' => ⟨h'.2,h'.1,h'.2.le.trans ht.2⟩⟩
    rw [heq,integral_indicator measurableSet_Iio]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iio,hi',integral_mul_const,
      integral_Icc_eq_integral_Ico]
  have hadd : (∫ p, S.indicator g p ∂μ.prod μ) + (∫ p, Sᶜ.indicator g p ∂μ.prod μ) =
      (∫ t, f t ∂μ)^2 := by
    rw [← integral_add h₁ h₂,sq,← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ S <;> simp [hp,g]
  rw [integral_prod_symm _ h₁,integral_prod _ h₂,integral_congr_ae he,integral_congr_ae he']
    at hadd
  refine ⟨h₁.integral_prod_right.congr he,?_⟩
  unfold μ at hadd
  linarith only [hadd]


end BoltzmannBlowup.Fluid.LerayFlight
