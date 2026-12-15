module

public import BoltzmannBlowup.Fluid.Gain.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The velocity scale set by the flight time

Section 4, `eq:mass` (4.2). We split at the single scale
`velocityScale`. Below it the flight length is bounded, and above it
the affine spatial profile has a uniformly controlled integral after
rescaling. The bounds are valid on either side of the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Gain

/-- Extended integral change of variables by a real dilation. -/
theorem lintegral_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    (∫⁻ x, f (r • x) ∂μ) =
      ENNReal.ofReal (|r|⁻¹ ^ Module.finrank ℝ E) * ∫⁻ x, f x ∂μ := by
  have h : (∫⁻ x, f (r • x) ∂μ) = ∫⁻ x, f x ∂μ.map (fun x => r • x) :=
    (lintegral_map_equiv f
      (Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit).toMeasurableEquiv).symm
  rw [h, Measure.map_addHaar_smul μ hr, lintegral_smul_measure, smul_eq_mul,
    abs_inv, abs_pow, inv_pow]

/-- Absolute estimates transform under a translated dilation by the
reciprocal determinant. -/
theorem IntegralBound.affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {B : ℝ}
    (h : IntegralBound μ f B) (y : E) {r : ℝ} (hr : r ≠ 0) :
    IntegralBound μ (fun z => f (y + r • z)) (|r|⁻¹ ^ Module.finrank ℝ E * B) := by
  refine ⟨mul_nonneg (by positivity) h.nonneg, ?_⟩
  rw [lintegral_dilate μ (fun x => ENNReal.ofReal |f (y + x)|) hr,
    lintegral_add_left_eq_self (fun x => ENNReal.ofReal |f x|),
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right h.le _

/-- The width exponent is positive. -/
theorem transportB_pos : 0 < transportB := by norm_num [transportB]

/-- The width exponent is less than one. -/
theorem transportB_lt_one : transportB < 1 := by norm_num [transportB]

/-- The truncated distance to the focus is positive off the focusing time. -/
theorem timeScale_pos {T t : ℝ} (ht : t ≠ T) : 0 < timeScale T t :=
  lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr ht.symm))

/-- The time weight dominates one. -/
theorem timeWeight_one {T t : ℝ} (ht : t ≠ T) : 1 ≤ timeWeight T t :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (timeScale_pos ht) (min_le_left _ _)
    (neg_nonpos.mpr transportB_pos.le)

/-- Velocity scale separating volume control from spatial localisation. -/
def velocityScale (T t : ℝ) : ℝ := timeScale T t ^ (-(1 : ℝ) / (1 + transportB))

/-- The splitting scale is at least one. -/
theorem velocityScale_one {T t : ℝ} (ht : t ≠ T) : 1 ≤ velocityScale T t :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (timeScale_pos ht) (min_le_left _ _)
    (by norm_num [transportB])

/-- Power of the velocity scale giving the time exponent in (4.2). -/
theorem velocityScale_pow {T t : ℝ} (ht : t ≠ T) (j : ℝ) :
    velocityScale T t ^ (3 - j) = timeScale T t ^ (-(3 - j) / (1 + transportB)) := by
  unfold velocityScale
  rw [← Real.rpow_mul (timeScale_pos ht).le]
  congr 1
  ring

/-- The scale is chosen to balance volume and localisation. -/
theorem velocityScale_balance {T t : ℝ} (ht : t ≠ T) :
    velocityScale T t * velocityScale T t ^ transportB * timeScale T t = 1 := by
  have hp := timeScale_pos ht
  have hr := zero_lt_one.trans_le (velocityScale_one ht)
  calc
    _ = velocityScale T t ^ (1 + transportB) * timeScale T t := by
      rw [Real.rpow_add hr, Real.rpow_one]
    _ = _ := by
      unfold velocityScale
      rw [← Real.rpow_mul hp.le, div_mul_cancel₀ _ (by norm_num [transportB] :
        1 + transportB ≠ 0), Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']

/-- The flight coefficient is at least the truncated time distance divided by ε. -/
theorem flight_lower {ε : ℝ} (hε : 0 < ε) (T t : ℝ) :
    timeScale T t / ε ≤ |(T - t) / ε| := by
  rw [abs_div, abs_of_pos hε]
  exact div_le_div_of_nonneg_right (min_le_right _ _) hε.le

/-- An upper bound uniform on the interval extending a unit beyond the focus. -/
theorem flight_upper {ε T t : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (ht : t ∈ Icc 0 (T + 1)) :
    |(T - t) / ε| ≤ (T + 1) / ε * timeScale T t := by
  rw [abs_div, abs_of_pos hε, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hε.le
  unfold timeScale
  rcases le_total 1 |T - t| with h | h
  · rw [min_eq_left h, mul_one, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · rw [min_eq_right h]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_left hT)

/-- At the splitting scale the flight displacement stays bounded. -/
theorem flight_scale_upper {ε T t : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (ht : t ∈ Icc 0 (T + 1)) (hne : t ≠ T) :
    |(T - t) / ε| * velocityScale T t ≤ (T + 1) / ε := by
  have hr := velocityScale_one hne
  have hp := timeScale_pos hne
  have h : timeScale T t * velocityScale T t ≤ 1 := by
    refine le_trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hr transportB_pos.le)) ?_
    rw [mul_assoc, mul_comm (timeScale T t), velocityScale_balance hne]
  refine (mul_le_mul_of_nonneg_right (flight_upper hε hT ht) (by linarith)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h

/-- Reciprocal spatial scaling at the splitting velocity. -/
theorem flight_scale_inverse {ε T t : ℝ} (hε : 0 < ε) (hne : t ≠ T) :
    |velocityScale T t ^ transportB * ((T - t) / ε)|⁻¹ ≤ ε * velocityScale T t := by
  have hR := zero_lt_one.trans_le (velocityScale_one hne)
  have hτ := timeScale_pos hne
  have hflight := (div_pos hτ hε).trans_le (flight_lower hε T t)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _), inv_le_iff_one_le_mul₀ (by positivity)]
  calc
    1 = velocityScale T t ^ transportB * (timeScale T t / ε) * (ε * velocityScale T t) := by
      rw [← velocityScale_balance hne]
      field_simp
    _ ≤ _ := by rw [mul_comm (ε * velocityScale T t)]; gcongr; exact flight_lower hε T t

end BoltzmannBlowup.Fluid.Gain
