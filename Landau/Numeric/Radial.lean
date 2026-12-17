module

public import Landau.Conservation.Mass
public import Landau.Data.Radial
public import Landau.Data.Localisation
public import Landau.Hydro.Scale
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical bounds for the radial integrals of the datum

Section 1.2, after (1.2) (`eq:data`). The spatial integral is bounded
by the mass of the regularised Coulomb source. For the two critical
velocity integrals we compare the integrand in polar coordinates to
the derivative of a negative power of the logarithmic weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real

namespace Landau.Numeric

/-- The spatial localisation has mass at most six. -/
theorem integral_Phi_le : (∫ y, Phi y) ≤ 6 := by
  have hi (y : Vel) : 6 * Phi y ≤ Conservation.source 1 y := by
    have he : Conservation.radius 1 y = bracket y := by simp [Conservation.radius, bracket]
    rw [Conservation.source, he, one_pow, mul_one, Phi, ← bracket_sq, ← pow_mul, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (bracket_pos _) _)
      (pow_le_pow_right₀ (one_le_bracket _) (by decide))
  have h := integral_mono (integrable_Phi.const_mul 6) Conservation.integrable_source_one hi
  rw [integral_const_mul, Conservation.integral_source_one] at h
  linarith only [h, pi_lt_four]

/-- Radial integrand controlling the borderline moments, with logarithmic
power 1 + α. -/
def logDensity (α r : ℝ) : ℝ := (exp 1 + r)⁻¹ * L r ^ (-(α + 1))

private def primitive (α r : ℝ) : ℝ := -α⁻¹ * L r ^ (-α)

private theorem primitive_deriv {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    HasDerivAt (primitive α) (logDensity α r) r := by
  have he : 0 < exp 1 + r := by positivity
  have hl : HasDerivAt L (1 / (exp 1 + r)) r :=
    ((hasDerivAt_id' r).const_add (exp 1)).log he.ne'
  refine ((hl.rpow_const (p := -α) (.inl (L_pos hr).ne')).const_mul (-α⁻¹)).congr_deriv ?_
  rw [logDensity, show -α - 1 = -(α + 1) by ring]
  field_simp

private theorem primitive_limit {α : ℝ} (hα : 0 < α) :
    Tendsto (primitive α) atTop (𝓝 0) := by
  unfold primitive
  simpa only [Function.comp_apply, mul_zero] using
    (((tendsto_rpow_neg_atTop hα).comp tendsto_L).const_mul (-α⁻¹))

private theorem logDensity_nonneg (α : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ logDensity α r :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.rpow_nonneg (L_pos hr).le _)

/-- Integrability of the one-dimensional comparison function. -/
theorem integrableOn_logDensity {α : ℝ} (hα : 0 < α) :
    IntegrableOn (logDensity α) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hr => primitive_deriv hα hr)
    (fun _ hr => logDensity_nonneg _ (le_of_lt hr)) (primitive_limit hα)

/-- Its exact integral is the reciprocal excess logarithmic exponent. -/
theorem integral_logDensity {α : ℝ} (hα : 0 < α) :
    (∫ r in Ioi (0 : ℝ), logDensity α r) = α⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hr => primitive_deriv hα hr)
    (fun _ hr => logDensity_nonneg _ (le_of_lt hr)) (primitive_limit hα)]
  simp [primitive, L]

private def critical (α r : ℝ) : ℝ :=
  let R := √(1 + r ^ 2)
  (R ^ 3 * L R ^ (α + 1))⁻¹

private theorem critical_le {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    r ^ 2 * critical α r ≤ 4 * logDensity α r := by
  let R := √(1 + r ^ 2)
  have h1 : 1 ≤ R := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hR : 0 < R := zero_lt_one.trans_le h1
  have hr' : r ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have he : exp 1 + r ≤ 4 * R := by linarith only [exp_one_lt_three, h1, hr']
  have hl := Real.rpow_le_rpow (L_pos hr).le (L_strictMonoOn.monotoneOn hr hR.le hr')
    (show 0 ≤ α + 1 by positivity)
  have hl' := Real.rpow_pos_of_pos (L_pos hr) (α + 1)
  calc
    _ ≤ R ^ 2 * (R ^ 3 * L r ^ (α + 1))⁻¹ :=
      mul_le_mul (pow_le_pow_left₀ hr hr' _)
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity)))
        (inv_nonneg.mpr (mul_nonneg (pow_pos hR _).le (hl'.le.trans hl))) (sq_nonneg _)
    _ = R⁻¹ * (L r ^ (α + 1))⁻¹ := by field_simp
    _ ≤ _ := by
      rw [logDensity, Real.rpow_neg (L_pos hr).le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hl'.le)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hR (by positivity), one_mul]
      exact he

/-- A single bound for the critical weights in three dimensions. -/
theorem integral_critical_le {α : ℝ} (hα : 0 < α) :
    (∫ v : Vel, (bracket v ^ 3 * L (bracket v) ^ (α + 1))⁻¹) ≤ 64 * α⁻¹ := by
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  have h : (∫ r in Ioi (0 : ℝ), r ^ 2 * critical α r) ≤ 4 * α⁻¹ := by
    rw [← integral_logDensity hα, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((integrableOn_logDensity hα).const_mul 4) ?_
    · refine .of_forall fun r => ?_
      have hl := L_pos (Real.sqrt_nonneg (1 + r ^ 2))
      dsimp [critical]
      positivity
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact critical_le hα (le_of_lt hr)
  change (∫ v : Vel, critical α ‖v‖) ≤ _
  rw [integral_fun_norm_addHaar (volume : Measure Vel) (critical α),
    show Module.finrank ℝ Vel = 3 by simp [Vel], hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (inv_pos.mpr hα).le]

/-- Explicit bound for the velocity factor of the squared H² majorant. -/
theorem integral_sobolev_weight_le :
    (∫ v : Vel, B (bracket v) ^ 2 * D (bracket v)) ≤ 256 := by
  simp only [sobolev_weight_eq (bracket_pos _)]
  convert integral_critical_le (by norm_num : (0 : ℝ) < 1 / 4) using 1 <;> norm_num

/-- Explicit bound for the velocity factor of the total energy majorant. -/
theorem integral_energy_weight_le :
    (∫ v : Vel, bracket v ^ 2 * B (bracket v) * D (bracket v) ^ (-3 : ℤ)) ≤ 128 := by
  simp only [energy_weight_eq (bracket_pos _)]
  convert integral_critical_le (by norm_num : (0 : ℝ) < 1 / 2) using 1 <;> norm_num

end Landau.Numeric
