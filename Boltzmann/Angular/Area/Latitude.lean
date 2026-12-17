module

public import Boltzmann.Angular.Area.Moments
public import Boltzmann.Angular.Area.Determination
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The sphere-coordinate law in dimension three

For §1, `eq:boltz`, the cosine of the scattering angle is uniform
on [−1,1] under the normalised surface area. We prove this by the
explicit moment formula and polynomial determination.

Equation (1.1) (`eq:boltz`). See `Area.map_first` and `Area.map_latitude`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

/-- Normalised Lebesgue measure on the cosine interval. -/
def latitude : Measure ℝ :=
  ENNReal.ofReal (1/2) • volume.restrict (Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure latitude where
  measure_univ := by
    rw [latitude, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- The cosine lies in its physical interval. -/
theorem ae_latitude : ∀ᵐ x ∂latitude, x ∈ Icc (-1 : ℝ) 1 :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- The endpoints of the cosine interval have zero mass. -/
theorem ae_latitude_open : ∀ᵐ x ∂latitude, x ∈ Ioo (-1 : ℝ) 1 := by
  have h₁ : ∀ᵐ x ∂latitude, x ≠ -1 :=
    Measure.ae_smul_measure (ae_restrict_of_ae (by simp [ae_iff])) _
  have h₂ : ∀ᵐ x ∂latitude, x ≠ 1 :=
    Measure.ae_smul_measure (ae_restrict_of_ae (by simp [ae_iff])) _
  filter_upwards [ae_latitude, h₁, h₂] with x hx hn hp
  exact ⟨lt_of_le_of_ne hx.1 hn.symm, lt_of_le_of_ne hx.2 hp⟩

/-- Moments of the uniform measure on [−1,1]. -/
theorem integral_latitude_pow (n : ℕ) :
    (∫ t, t ^ n ∂latitude) = (1 - (-1 : ℝ) ^ (n+1)) / (2 * ((n : ℝ) + 1)) := by
  rw [latitude, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow, one_pow]
  field_simp

/-- The law of the first coordinate. -/
theorem map_first : (azimuth 0).map (fun z : Vel => z 0) = latitude := by
  have hm : Measurable (fun z : Vel => z 0) := by fun_prop
  have : IsProbabilityMeasure ((azimuth 0).map (fun z : Vel => z 0)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  refine eq_of_moments ?_ ae_latitude (fun n => ?_)
  · apply (ae_map_iff hm.aemeasurable (p := fun x => x ∈ Icc (-1 : ℝ) 1) measurableSet_Icc).mpr
    filter_upwards [ae_azimuth 0] with z hz
    exact abs_le.mp (coordinate_le hz.1 _)
  · rw [integral_map hm.aemeasurable
      (show Measurable (fun t : ℝ => t ^ n) by fun_prop).aestronglyMeasurable,
      integral_latitude_pow]
    exact moment_eq n

/-- The cosine law for any chosen unit axis. -/
theorem map_latitude {e : Vel} (he : ‖e‖ = 1) :
    (azimuth 0).map (fun z => ⟪e, z⟫) = latitude := by
  rw [map_coordinate_eq (he.trans (axis_norm 0).symm)]
  simp only [axis_coordinate, map_first]

end Boltzmann.Area
