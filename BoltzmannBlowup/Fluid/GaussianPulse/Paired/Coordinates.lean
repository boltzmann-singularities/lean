module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Axis
public import BoltzmannBlowup.Fluid.Pulse.Geometry

/-!
# Gaussian separation in the normalised velocity

For the positive current of `eq:free`, Pythagoras turns the radial
Gaussian of `eq:pulse` into one transverse and one axial Gaussian.
The first one is unaffected by translations along the flight or
reversal of its direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Paired

open Pulse Lift

/-- Pythagoras for the two coordinates, even at zero direction. -/
theorem coordinates_sq (w y : Vel) :
    ‖y‖^2 = ‖transverse w y‖^2 + (GaussianPulse.axial w y)^2 := by
  by_cases hw : w = 0
  · simp [hw, transverse, GaussianPulse.axial]
  have hn := norm_pos_iff.mpr hw
  have h := area_sq w y
  rw [mul_pow] at h
  rw [GaussianPulse.axial, div_pow]
  field_simp
  linarith only [h]

/-- The absolute axial coordinate is at most the distance from the origin. -/
theorem axial_bound (w y : Vel) : |GaussianPulse.axial w y| ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, coordinates_sq w y]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Changing the positive speed does not affect the axial coordinate. -/
theorem axial_scale {K : ℝ} (hK : 0 < K) (w y : Vel) :
    GaussianPulse.axial (K • w) y = GaussianPulse.axial w y := by
  rw [GaussianPulse.axial, GaussianPulse.axial, real_inner_smul_right,
    norm_smul_of_nonneg hK.le, mul_div_mul_left _ _ hK.ne']

/-- Reversing the direction changes the sign of the axial coordinate. -/
theorem axial_reverse (w y : Vel) :
    GaussianPulse.axial (-w) y = -GaussianPulse.axial w y := by
  rw [GaussianPulse.axial, GaussianPulse.axial, inner_neg_right, norm_neg, neg_div]

/-- A flight adds its signed length to the axial coordinate. -/
theorem axial_flight (w y : Vel) (L : ℝ) :
    GaussianPulse.axial w (y + L • w) = L * ‖w‖ + GaussianPulse.axial w y := by
  by_cases hw : w = 0
  · simp [hw, GaussianPulse.axial]
  have hn := norm_pos_iff.mpr hw
  rw [GaussianPulse.axial, GaussianPulse.axial, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Opposite directions have the same transverse projection. -/
theorem transverse_reverse (w y : Vel) : transverse (-w) y = transverse w y := by
  rw [transverse, transverse, inner_neg_right, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]

/-- The transverse coordinate is unchanged during free transport. -/
theorem transverse_flight (w y : Vel) (L : ℝ) :
    transverse w (y + L • w) = transverse w y := by
  by_cases hw : w = 0
  · simp [hw]
  have hn := norm_pos_iff.mpr hw
  rw [transverse, transverse, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    add_div, mul_div_cancel_right₀ _ (by positivity), add_smul]
  abel

/-- The positive integrand with the amplitude and the physical speed removed. -/
def kernel (n : ℕ) (L : ℝ) (y w : Vel) : ℝ :=
  ζ ‖w‖ * (factor (radius n) (transverse w y) *
    line n (L * ‖w‖ + GaussianPulse.axial w y))

/-- Exact factorisation after rescaling the velocity by the packet speed. -/
theorem kernel_eq (d : ℝ) (n : ℕ) (s : ℝ) (y w : Vel) :
    positivePart d n (y + s • (speed n • w), speed n • w) =
      (sc n (-d) * (speed n ^ 3)⁻¹) * kernel n (s * speed n) y w := by
  have hK := speed_pos n
  have hB := axialScale_pos n
  have hr := radius_pos n
  rw [positivePart, correction, gaussian, shape, smul_smul]
  simp only [norm_smul_of_nonneg hK.le, mul_div_cancel_left₀ _ hK.ne',
    norm_smul_of_nonneg hr.le, transverse_smul hK, axial_scale hK, kernel, line, factor,
    Real.norm_eq_abs, sq_abs]
  rw [mul_pow (radius n), coordinates_sq w, transverse_flight, axial_flight,
    mul_add, neg_add, Real.exp_add]
  rw [show (radius n * axialScale n)^2 *
      ((s * speed n * ‖w‖ + GaussianPulse.axial w y) / axialScale n)^2 =
      radius n ^ 2 * (s * speed n * ‖w‖ + GaussianPulse.axial w y)^2 by field_simp]
  ring

end BoltzmannBlowup.Fluid.GaussianPulse.Paired
