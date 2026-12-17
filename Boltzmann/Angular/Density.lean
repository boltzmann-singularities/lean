module

public import Boltzmann.Angular.Law
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The half-angle density

For `eq:change` (2.1), `eq:slow` and `eq:small` the map θ ↦ tan(θ/2)
has an explicit inverse. We apply the change of variables theorem to that
inverse, keeping track of exceptional sets in (N). `AngularLaw.μ_eq` gives
the Lebesgue density, and `AngularLaw.density_bounds` transfers both power
bounds and the upper bound away from zero to ρ.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set
open scoped Real ENNReal

/-- The inverse of the tangent half-angle substitution is measurable. -/
theorem measurable_angle : Measurable angle :=
  measurable_const.mul Real.continuous_arctan.measurable

/-- The image of the complete interval under the inverse chart. -/
theorem angle_image : angle '' Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (π / 2) := by
  ext θ
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact angle_mem_iff.mpr hr,
    fun h => ⟨rho θ, rho_mem h, angle_rho h⟩⟩

/-- The two angles are comparable, including at the equator. -/
theorem angle_bounds {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : r ≤ angle r ∧ angle r ≤ 2 * r := by
  have hsqrt : Real.sqrt (1 + r ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    nlinarith [hr.1, hr.2]
  have harc := Real.arctan_pos.mpr hr.1
  have hs := Real.sin_le harc.le
  rw [Real.sin_arctan, div_le_iff₀ (by positivity)] at hs
  constructor
  · refine hs.trans ?_
    rw [angle, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hsqrt harc.le
  · exact mul_le_mul_of_nonneg_left (Real.arctan_le_self hr.1.le) (by norm_num)

/-- Jacobian dθ/dρ. -/
def angleJac (r : ℝ) : ℝ := 2 / (1 + r ^ 2)

/-- The angular Jacobian is strictly positive. -/
theorem angleJac_pos (r : ℝ) : 0 < angleJac r := by unfold angleJac; positivity

/-- Bounds on the Jacobian on the physical interval. -/
theorem angleJac_bounds {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    1 ≤ angleJac r ∧ angleJac r ≤ 2 := by
  rw [angleJac, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [hr.1, hr.2]

/-- The Jacobian of the inverse angular substitution. -/
theorem hasDerivAt_angle (r : ℝ) : HasDerivAt angle (angleJac r) r := by
  simpa only [angleJac, angle, mul_one_div] using! (Real.hasDerivAt_arctan r).const_mul 2

/-- Change of variables for arbitrary nonnegative functions on the physical
angular interval, without a prior integrability requirement. -/
theorem lintegral_angle (f : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Ioc (0 : ℝ) (π / 2), f θ) =
      ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (angleJac r) * f (angle r) := by
  rw [← angle_image]
  exact lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc
    (fun r _ => (hasDerivAt_angle r).hasDerivWithinAt) (angle_strictMono.monotone.monotoneOn _) f

/-- Measure identity for the inverse angular substitution. -/
theorem map_angle :
    Measure.map angle ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun r => ENNReal.ofReal (angleJac r))) = volume.restrict (Ioc (0 : ℝ) (π / 2)) := by
  ext A hA
  rw [Measure.map_apply measurable_angle hA, withDensity_apply _ (hA.preimage measurable_angle),
    ← lintegral_indicator (hA.preimage measurable_angle),
    ← setLIntegral_one, ← lintegral_indicator hA, lintegral_angle]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases h : angle r ∈ A <;> simp [indicator, h]

/-- Transfer almost-everywhere information in (N) through the chart. -/
theorem ae_angle {P : ℝ → Prop} (h : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (π / 2)), P θ) :
    ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), P (angle r) := by
  rw [← map_angle] at h
  have hm : Measurable (fun r => ENNReal.ofReal (angleJac r)) := by
    unfold angleJac
    fun_prop
  exact ((ae_withDensity_iff hm).mp
    (ae_of_ae_map measurable_angle.aemeasurable h)).mono fun r hr =>
      hr (ENNReal.ofReal_pos.mpr (angleJac_pos r)).ne'

namespace AngularLaw

variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- Density in the half-angle variable. -/
def density (r : ℝ) : ℝ := angleJac r * L.β (angle r)

/-- The angular density is measurable. -/
theorem measurable_density : Measurable L.density :=
  (show Measurable angleJac by unfold angleJac; fun_prop).mul (L.measurable.comp measurable_angle)

/-- Non-negativity of the density on physical angles. -/
theorem density_nonneg {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : 0 ≤ L.density r :=
  mul_nonneg (angleJac_pos r).le (L.nonneg _ (angle_mem_iff.mpr hr))

/-- The measure of §2 is the measure given by the half-angle density. -/
theorem μ_eq : L.μ =
    (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun r => ENNReal.ofReal (L.density r)) := by
  ext A hA
  rw [μ, thetaMeasure, Measure.map_apply measurable_rho hA,
    withDensity_apply _ (hA.preimage measurable_rho), ← lintegral_indicator (hA.preimage measurable_rho),
    lintegral_angle, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases h : r ∈ A <;>
    simp [indicator, rho_angle, h, density, ENNReal.ofReal_mul (angleJac_pos r).le]


/-- Condition (N) gives a global upper power bound and a lower power bound
on some interval adjacent to zero, in half-angle coordinates. -/
theorem density_bounds (A : AngularLaw s true) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1),
        A.density r ≤ C * r ^ (-1 - 2 * s) ∧
        (r < r₀ → c * r ^ (-1 - 2 * s) ≤ A.density r) := by
  obtain ⟨θ₀, hθ₀, c, C, hc, hC, hsmall, hlarge⟩ := A.noncutoff rfl
  have h1 := ae_angle (ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp hsmall))
  have h2 := ae_angle (ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp hlarge))
  refine ⟨rho θ₀, rho_mem hθ₀, c * 2 ^ (-1 - 2 * s), 2 * C, by positivity, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1, h2] with r hr hsmall' hlarge'
  have hθ := angle_mem_iff.mpr hr
  have he : -1 - 2 * s ≤ 0 := by linarith [A.s_nonneg]
  have hβ : 0 ≤ A.β (angle r) := A.nonneg _ hθ
  obtain ⟨hlo, hhi⟩ := angleJac_bounds hr
  obtain ⟨ha, hb⟩ := angle_bounds hr
  constructor
  · rw [density, mul_assoc]
    refine mul_le_mul hhi ?_ hβ (by norm_num)
    rcases lt_or_ge (angle r) θ₀ with h | h
    · exact (hsmall' ⟨hθ.1, h⟩).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr.1 ha he) hC.le)
    · exact (hlarge' ⟨h, hθ.2⟩).trans (le_mul_of_one_le_right hC.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 he))
  · intro h
    have hlt := angle_strictMono h
    rw [angle_rho hθ₀] at hlt
    rw [density, mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.1.le]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθ.1 hb he) hc.le).trans
      ((hsmall' ⟨hθ.1, hlt⟩).1.trans (le_mul_of_one_le_left hβ hlo))

/-- The upper estimate can use any larger order, as in the logarithmic case
of the geometry lemma. -/
theorem density_upper (A : AngularLaw s true) {σ : ℝ} (hσ : s ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1),
      A.density r ≤ C * r ^ (-1 - 2 * σ) := by
  obtain ⟨_, _, _, C, _, hC, h⟩ := A.density_bounds
  refine ⟨C, hC, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h] with r hr h'
  exact h'.1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith)) hC.le)

end AngularLaw
end Boltzmann
