module

public import BoltzmannBlowup.Fluid.Gain.Scale
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The integrable time singularity

Section 4, `sec:gain`, and Section 5, `sec:perturbation`. Theorem
`timeWeight_uniform` gives a uniform bound even when the singular
time is translated. This yields both `integrableOn_timeWeight` and the
integral needed on fast flights in Section 6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Gain

/-- Restrict an absolute estimate to any subset of the domain. -/
theorem IntegralBound.restrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {B : ℝ} (h : IntegralBound μ f B) (s : Set α) :
    IntegralBound (μ.restrict s) f B :=
  ⟨h.nonneg, (lintegral_mono' Measure.restrict_le_self le_rfl).trans h.le⟩

/-- The time majorant is measurable, including at its exceptional time. -/
theorem measurable_timeWeight (T : ℝ) : Measurable (timeWeight T) := by
  unfold timeWeight timeScale
  fun_prop

/-- Nonnegativity everywhere, including the real power convention at focus. -/
theorem timeWeight_nonneg (T t : ℝ) : 0 ≤ timeWeight T t :=
  Real.rpow_nonneg (le_min zero_le_one (abs_nonneg _)) _

/-- Integrable singular part of the time weight, centred at zero. -/
private def singularTime (t : ℝ) :=
  (ball (0 : ℝ) 1).indicator (fun s => ‖s‖ ^ (-transportB)) t

private theorem singular_nonneg (t : ℝ) : 0 ≤ singularTime t := by
  unfold singularTime
  exact indicator_nonneg (fun _ _ => by positivity) _

private theorem singular_measurable : Measurable singularTime :=
  (show Measurable (fun s : ℝ => ‖s‖ ^ (-transportB)) by fun_prop).indicator measurableSet_ball

private theorem singular_integrable : Integrable singularTime := by
  unfold singularTime
  rw [integrable_indicator_iff measurableSet_ball,
    integrableOn_fun_norm_addHaar volume (f := fun r => r ^ (-transportB))]
  simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul]
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegral.intervalIntegrable_rpow' (neg_lt_neg transportB_lt_one)).1

private theorem timeWeight_le (T t : ℝ) : timeWeight T t ≤ 1 + singularTime (t - T) := by
  unfold timeWeight timeScale
  rw [abs_sub_comm]
  rcases lt_or_ge |t - T| 1 with h | h
  · have hs : t - T ∈ ball (0 : ℝ) 1 := by simpa [Real.dist_eq] using h
    rw [min_eq_right h.le, singularTime, indicator_of_mem hs, Real.norm_eq_abs]
    exact le_add_of_nonneg_left zero_le_one
  · rw [min_eq_left h, Real.one_rpow]
    exact le_add_of_nonneg_right (singular_nonneg _)

/-- The integral over a bounded interval is at most its length plus a
constant independent of the centre of the singularity. -/
theorem timeWeight_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ T a b : ℝ, a ≤ b →
      IntegralBound (volume.restrict (Icc a b)) (timeWeight T) (b - a + C) := by
  let D := ∫ t, singularTime t
  have hD : 0 ≤ D := integral_nonneg singular_nonneg
  have hd : IntegralBound volume singularTime (1 + D) :=
    IntegralBound.of_nonneg singular_nonneg singular_integrable (le_add_of_nonneg_left zero_le_one)
  refine ⟨1 + D, by positivity, fun T a b hab => ?_⟩
  have h₁ : IntegralBound (volume.restrict (Icc a b)) (fun _ : ℝ => 1) (b - a) := by
    refine IntegralBound.of_nonneg (fun _ => zero_le_one) (integrableOn_const measure_Icc_lt_top.ne) ?_
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_one]
  have h₂ := (hd.comp (measurePreserving_sub_right volume T) singular_measurable).restrict
    (Icc a b)
  exact (h₁.add h₂ measurable_const).mono fun t => by
    rw [abs_of_nonneg (timeWeight_nonneg _ _)]
    exact timeWeight_le T t

/-- Local integrability of the time majorant across the focus. -/
theorem integrableOn_timeWeight (T a b : ℝ) : IntegrableOn (timeWeight T) (Icc a b) := by
  rcases le_or_gt a b with h | h
  · obtain ⟨_, _, H⟩ := timeWeight_uniform
    exact (H T a b h).integrable (measurable_timeWeight T)
  · rw [Icc_eq_empty_of_lt h]
    exact integrableOn_empty

end BoltzmannBlowup.Fluid.Gain
