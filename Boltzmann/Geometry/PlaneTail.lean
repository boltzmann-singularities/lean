module

public import Boltzmann.Geometry.Plane
public import Boltzmann.Geometry.Convolution
public import Boltzmann.Geometry.IntegralBound

/-!
# A uniform integral in every perpendicular plane

Section 3, `eq:large` (3.3). The factor τ² in `lintegral_plane_tail` is the
planar Jacobian. Orthogonal projection of the translation decreases
the bracket, allowing the same constant for all translations and axes.
We state the estimate with the normalised azimuthal law from `eq:change`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Set Filter
open scoped ENNReal Real

/-- The planar bracket with inverse exponent b. -/
def planeTail (b : ℝ) (z : Plane) : ℝ :=
  Real.sqrt (1 + ‖z‖ ^ 2) ^ (-b)

/-- The planar tail is positive. -/
theorem planeTail_pos (b : ℝ) (z : Plane) : 0 < planeTail b z := by
  unfold planeTail
  positivity

/-- Absolute convergence above the planar dimension. -/
theorem integrable_planeTail {b : ℝ} (hb : 2 < b) : Integrable (planeTail b) := by
  have hd : (Module.finrank ℝ Plane : ℝ) < b := by simpa [Plane] using hb
  refine (integrable_rpow_neg_one_add_norm_sq hd).congr (Eventually.of_forall fun z => ?_)
  exact Real.rpow_div_two_eq_sqrt _ (by positivity)

/-- Integral normalised by the total circle length. -/
def planeMass (b : ℝ) : ℝ := (∫ z, planeTail b z) / (2 * π)

/-- Nonnegativity of the normalised plane integral. -/
theorem planeMass_nonneg (b : ℝ) : 0 ≤ planeMass b :=
  div_nonneg (integral_nonneg (fun z => (planeTail_pos _ z).le)) (by positivity)

/-- Bound on a translated and scaled plane. -/
theorem scaled_plane_bound {b : ℝ} (hb : 2 < b) (τ : ℝ) (y : Plane) :
    IntegralBound (fun z : Plane => τ ^ 2 * planeTail b (y + τ • z))
      (2 * π * planeMass b) volume := by
  have he : 2 * π * planeMass b = ∫ z, planeTail b z := by
    rw [planeMass, mul_div_cancel₀ _ (by positivity)]
  by_cases hτ : τ = 0
  · rw [he]
    constructor
    · simp [hτ]
    · simpa [hτ] using (show 0 ≤ ∫ z, planeTail b z from
        integral_nonneg fun z => (planeTail_pos _ z).le)
  refine ⟨((integrable_comp_smul_iff volume _ hτ).mpr
    ((integrable_planeTail hb).comp_add_left y)).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun z : Plane => planeTail b (y + z)) τ, show Module.finrank ℝ Plane = 2 by simp [Plane],
    abs_inv, abs_of_nonneg (sq_nonneg _), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
      (pow_ne_zero 2 hτ), one_mul, integral_add_left_eq_self (planeTail b), he]

/-- The planar bound after projecting an arbitrary three-dimensional translation. -/
theorem embedded_plane_bound {b : ℝ} (hb : 2 < b) {e : Vel} (he : e ≠ 0)
    (τ : ℝ) (x : Vel) :
    IntegralBound (fun z : Plane => τ ^ 2 * bracket (x + τ • planeMap he z) ^ (-b))
      (2 * π * planeMass b) volume := by
  obtain ⟨y, hy⟩ := exists_plane_projection he x
  apply (scaled_plane_bound hb τ y).mono
  · unfold bracket
    fun_prop
  · intro z
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (bracket_pos _).le _)
  intro z
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  apply Real.sqrt_le_sqrt
  have h := hy (τ • z)
  rw [map_smul] at h
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2)

/-- The two-dimensional estimate in `eq:large`, written in polar coordinates.
The Jacobian τ² is included in the integrand, so the conclusion holds at τ = 0. -/
theorem lintegral_plane_tail {b : ℝ} (hb : 2 < b) {e : Vel} (he : e ≠ 0)
    (τ : ℝ) (x : Vel) :
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal
      (r * (τ ^ 2 * bracket (x + τ • r • ω) ^ (-b))) ∂azimuth e) ≤
      ENNReal.ofReal (planeMass b) := by
  let f := fun z : Vel => ENNReal.ofReal (τ ^ 2 * bracket (x + τ • z) ^ (-b))
  have hm : Measurable f := by unfold f bracket; fun_prop
  have h := (embedded_plane_bound hb he τ x).lintegral (fun z =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (bracket_pos _).le _))
  rw [lintegral_azimuth_plane he (f := f) hm, ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity)] at h
  have h' := (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (show 0 < 2 * π by positivity)).ne' ENNReal.ofReal_ne_top).mp h
  refine le_trans ?_ h'
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  have hr' : 0 ≤ r := (show 0 < r from hr).le
  simp only [f, ENNReal.ofReal_mul hr', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Boltzmann.Geometry
