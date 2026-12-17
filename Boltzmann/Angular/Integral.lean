module

public import Boltzmann.Angular.Density
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integration against the angular density

The tail and cancellation estimates of §2 (`eq:slow` (2.2)) and §4 (`eq:small`)
are proved with real-valued integrals. `AngularLaw.integrableOn_iff` and
`AngularLaw.integralOn_eq` reduce both finiteness and quadratures to the
density on (0,1]. `AngularLaw.quadratic_moment` treats small angles, and
`AngularLaw.outer_mass` treats angles bounded away from zero.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.AngularLaw
open MeasureTheory Set
open scoped ENNReal
variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- The angular measure has no atoms, since it is absolutely continuous. -/
instance : NullSingletonClass L.μ := by
  rw [L.μ_eq]
  infer_instance

/-- Reduction of angular integrability to Lebesgue integrability. -/
theorem integrableOn_iff {D : Set ℝ} (hD : MeasurableSet D) (hsub : D ⊆ Ioc (0 : ℝ) 1)
    (f : ℝ → ℝ) :
    IntegrableOn f D L.μ ↔ IntegrableOn (fun r => L.density r * f r) D := by
  rw [IntegrableOn, L.μ_eq, restrict_withDensity hD, Measure.restrict_restrict_of_subset hsub,
    integrable_withDensity_iff_integrable_smul' L.measurable_density.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hD] with r hr
  rw [ENNReal.toReal_ofReal (L.density_nonneg (hsub hr)), smul_eq_mul]

/-- Reduction of the angular integral to a Lebesgue integral. -/
theorem integralOn_eq {D : Set ℝ} (hD : MeasurableSet D) (hsub : D ⊆ Ioc (0 : ℝ) 1)
    (f : ℝ → ℝ) :
    (∫ r in D, f r ∂L.μ) = ∫ r in D, L.density r * f r := by
  rw [L.μ_eq, restrict_withDensity hD, Measure.restrict_restrict_of_subset hsub,
    integral_withDensity_eq_integral_toReal_smul L.measurable_density.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with r hr
  rw [ENNReal.toReal_ofReal (L.density_nonneg (hsub hr)), smul_eq_mul]

/-- Real mass as an integral in the half-angle coordinate. -/
theorem real_eq {D : Set ℝ} (hD : MeasurableSet D) (hsub : D ⊆ Ioc (0 : ℝ) 1) :
    L.μ.real D = ∫ r in D, L.density r := by
  simpa [setIntegral_const] using L.integralOn_eq hD hsub (fun _ => 1)

/-- Real-valued angular integral on the full support. -/
theorem integral_eq (f : ℝ → ℝ) :
    (∫ r, f r ∂L.μ) = ∫ r in Ioc (0 : ℝ) 1, L.density r * f r := by
  simpa only [Measure.restrict_eq_self_of_ae_mem L.ae_mem] using
    L.integralOn_eq measurableSet_Ioc (Subset.refl _) f

/-- Integrability on the full support. -/
theorem integrable_iff (f : ℝ → ℝ) :
    Integrable f L.μ ↔ IntegrableOn (fun r => L.density r * f r) (Ioc (0 : ℝ) 1) := by
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem L.ae_mem] using
    L.integrableOn_iff measurableSet_Ioc (Subset.refl _) f

/-- A finite mass away from zero follows from integrability of the density. -/
theorem finite_of_integrable_density {D : Set ℝ} (hD : MeasurableSet D)
    (hsub : D ⊆ Ioc (0 : ℝ) 1) (h : IntegrableOn L.density D) : L.μ D < ∞ := by
  have h' := (L.integrableOn_iff hD hsub (fun _ => 1)).mpr (by simpa)
  have hfin : IsFiniteMeasure (L.μ.restrict D) :=
    (integrable_const_iff.mp h').resolve_left one_ne_zero
  simpa using measure_lt_top (L.μ.restrict D) univ

variable (A : AngularLaw s true) {σ C : ℝ}

private theorem moment_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hσ : σ < 1)
    (h : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1),
        A.density r ≤ C * r ^ (-1 - 2 * σ)) :
    IntegrableOn (fun r : ℝ => r ^ 2) (Ioc 0 a) A.μ ∧
    (∫ r in Ioc 0 a, r ^ 2 ∂A.μ) ≤ C * (a ^ (2 - 2 * σ) / (2 - 2 * σ)) := by
  have sub : Ioc 0 a ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right ha'
  have hm : IntegrableOn (fun r : ℝ => C * r ^ (1 - 2 * σ)) (Ioc 0 a) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
      (by linarith : -1 < 1 - 2 * σ)).1.const_mul C
  have hle : ∀ᵐ r ∂volume.restrict (Ioc 0 a), A.density r * r ^ 2 ≤ C * r ^ (1 - 2 * σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset sub h] with r hr hd
    refine (mul_le_mul_of_nonneg_right hd (sq_nonneg r)).trans ?_
    rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hr.1]
    rw [show -1 - 2 * σ + 2 = 1 - 2 * σ by ring]
  have hint : IntegrableOn (fun r => A.density r * r ^ 2) (Ioc 0 a) := by
    apply Integrable.mono' hm (A.measurable_density.mul (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hle] with r hr hl
    change ‖A.density r * r ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (A.density_nonneg (sub hr)) (sq_nonneg _))]
    exact hl
  rw [A.integrableOn_iff measurableSet_Ioc sub, A.integralOn_eq measurableSet_Ioc sub]
  refine ⟨hint, (integral_mono_ae hint hm hle).trans ?_⟩
  rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by linarith)), show 1 - 2 * σ + 1 = 2 - 2 * σ by ring,
    Real.zero_rpow (by linarith), sub_zero]


/-- Finite quadratic moment of every angular law, including the logarithmically
infinite one. -/
theorem integrable_sq : Integrable (fun r : ℝ => r ^ 2) L.μ := by
  cases N with
  | false =>
    apply (integrable_const (μ := L.μ) (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [L.ae_mem] with r hr
    change ‖r ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hr.1, hr.2]
  | true =>
    obtain ⟨C, _, h⟩ := L.density_upper (le_refl s)
    have hsq := (L.moment_bound zero_lt_one le_rfl L.s_lt h).1
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem L.ae_mem] at hsq

/-- Sharp small-angle moment estimate underlying `eq:small`. The exponent σ
can be taken slightly larger than s in the logarithmic case. -/
theorem quadratic_moment (hσ : s ≤ σ) (hσ' : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a →
      (∫ r in Ioc 0 a, r ^ 2 ∂A.μ) ≤ K * a ^ (2 - 2 * σ) := by
  obtain ⟨C, hC, h⟩ := A.density_upper hσ
  have hpos : 0 < 2 - 2 * σ := by linarith
  refine ⟨C / (2 - 2 * σ), by positivity, fun a ha => ?_⟩
  have heq : Ioc 0 a =ᵐ[A.μ] Ioc 0 (min a 1) := by
    filter_upwards [A.ae_mem] with r hr
    simp [hr.2]
  rw [setIntegral_congr_set heq]
  refine (A.moment_bound (lt_min ha zero_lt_one) (min_le_right a 1) hσ' h).2.trans ?_
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min ha.le zero_le_one) (min_le_left a 1)
      hpos.le) hC.le) hpos.le

/-- Integrability of the half-angle density outside any neighbourhood of the pole,
and comparison with the power law in that region. -/
theorem outer_mass (hσ : s ≤ σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a →
      IntegrableOn A.density (Ioc a 1) ∧
      A.μ.real (Ioc a 1) ≤ K * (∫ r in Ioc a (1 : ℝ), r ^ (-1 - 2 * σ)) := by
  obtain ⟨K, hK, h⟩ := A.density_upper hσ
  refine ⟨K, hK, fun a ha => ?_⟩
  have sub : Ioc a 1 ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left ha.le
  have hp : IntegrableOn (fun r : ℝ => K * r ^ (-1 - 2 * σ)) (Ioc a 1) :=
    (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -1 - 2 * σ)
      (Or.inr (notMem_uIcc_of_lt ha zero_lt_one))).1.const_mul K
  have hle := ae_restrict_of_ae_restrict_of_subset sub h
  have hint : IntegrableOn A.density (Ioc a 1) := by
    apply Integrable.mono' hp A.measurable_density.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hle] with r hr hl
    rw [Real.norm_eq_abs, abs_of_nonneg (A.density_nonneg (sub hr))]
    exact hl
  refine ⟨hint, ?_⟩
  rw [A.real_eq measurableSet_Ioc sub, ← integral_const_mul]
  exact integral_mono_ae hint hp hle

/-- Finite angular mass on every interval separated from zero. -/
theorem finite_outer {a : ℝ} (ha : 0 < a) : L.μ (Ioc a 1) < ∞ := by
  cases N with
  | false => exact measure_lt_top _ _
  | true =>
    obtain ⟨_, _, h⟩ := L.outer_mass le_rfl
    exact L.finite_of_integrable_density measurableSet_Ioc
      (Ioc_subset_Ioc_left ha.le) (h a ha).1

/-- Finite mass of the closed tail in the sign argument after `eq:slow`. -/
theorem finite_outer_closed {a : ℝ} (ha : 0 < a) : L.μ (Icc a 1) < ∞ := by
  rw [← measure_congr Ioc_ae_eq_Icc]
  exact L.finite_outer ha

end Boltzmann.AngularLaw
