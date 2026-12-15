module

public import BoltzmannBlowup.Collision.RadialFrame
public import BoltzmannBlowup.Conservation.Polar
public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Uniformity of the axial projection of a scattering direction

In three velocity dimensions the cosine with a fixed axis in (1.1),
`eq:boltzmann`, has uniform law on (−1,1). We prove this by evaluating
the same nonnegative integral in the unit ball in cylindrical and in
spherical coordinates. The normalising constant follows by testing with
the constant function one. The main result `lintegral_scattering_inner`
is used for the velocity-weight criterion in Remark 3 (`rem:schwartz`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace Pointwise

namespace BoltzmannBlowup

private theorem axial_dilation (F : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ x in Ioo (-r) r, F (x / r)) = ENNReal.ofReal r * ∫⁻ t in Ioo (-1) 1, F t := by
  rcases hr.eq_or_lt with h | hr
  · rw [← h, neg_zero, Ioo_self, setLIntegral_empty, ENNReal.ofReal_zero, zero_mul]
  have hmap : (fun t => r * t) '' Ioo (-1) 1 = Ioo (-r) r := by
    change (fun t => r • t) '' Ioo (-1 : ℝ) 1 = _
    rw [image_smul, LinearOrderedField.smul_Ioo hr, mul_neg_one, mul_one]
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt (fun s => r * s) r (Ioo (-1) 1) t :=
    fun t _ => by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt
  have hi : InjOn (fun t => r * t) (Ioo (-1 : ℝ) 1) :=
    fun _ _ _ _ h => mul_left_cancel₀ hr.ne' h
  rw [← hmap, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by
    simp only [abs_of_pos hr, mul_div_cancel_left₀ t hr.ne']

/-- Angular test function in the unit ball, expressed using the squared radius. -/
private def axialTest (F : ℝ → ℝ≥0∞) (x q : ℝ) : ℝ≥0∞ :=
  if q < 1 then F (x / Real.sqrt q) else 0

private theorem axial_test_measurable {F : ℝ → ℝ≥0∞} (hm : Measurable F) :
    Measurable (Function.uncurry (axialTest F)) := by
  unfold Function.uncurry axialTest
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (hm.comp (by fun_prop)) measurable_const

private theorem axial_test_cylinder {e : Vel} (he : ‖e‖ = 1) {F : ℝ → ℝ≥0∞}
    (hm : Measurable F) :
    (∫⁻ w : Vel, axialTest F ⟪e, w⟫ (‖w‖ ^ 2)) =
      (ENNReal.ofReal π * ∫⁻ q in Iio (1 : ℝ), ENNReal.ofReal (Real.sqrt q)) *
        ∫⁻ t in Ioo (-1) 1, F t := by
  rw [lintegral_axial he (axial_test_measurable hm), mul_assoc,
    ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Iio]
  congr 1
  refine lintegral_congr fun q => ?_
  by_cases h : q < 1
  · rw [indicator_of_mem (mem_Iio.mpr h)]
    simp only [axialTest, ite_eq_left h]
    exact axial_dilation F (Real.sqrt_nonneg q)
  · rw [indicator_of_notMem (show q ∉ Iio 1 from h)]
    simp only [axialTest, ite_eq_right h, lintegral_zero]

private theorem axial_test_polar (e : Vel) {F : ℝ → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ w : Vel, axialTest F ⟪e, w⟫ (‖w‖ ^ 2)) =
      (ENNReal.ofReal (1 / 3) * ENNReal.ofReal (4 * π)) *
        ∫⁻ σ, F ⟪e, σ.val⟫ ∂scattering := by
  let one : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let μ := (volume : Measure Vel).toSphere
  let J := ∫⁻ σ, F ⟪e, σ.val⟫ ∂μ
  have htest (r : Ioi (0 : ℝ)) :
      (∫⁻ σ, axialTest F ⟪e, r.val • σ.val⟫ (‖r.val • σ.val‖ ^ 2) ∂μ) =
        (Iio one).indicator (fun _ => J) r := by
    have hr : 0 < r.val := r.property
    have he (σ : sphere (0 : Vel) 1) : ‖r.val • σ.val‖ = r.val := by
      have hσ : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
      rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg hr.le]
    have hs : r.val ^ 2 < 1 ↔ r.val < 1 := by
      constructor <;> intro h <;> nlinarith
    by_cases h : r.val < 1
    · rw [indicator_of_mem (show r ∈ Iio one from h)]
      simp only [he, axialTest, hs, ite_eq_left h, Real.sqrt_sq hr.le, real_inner_smul_right,
        mul_div_cancel_left₀ _ hr.ne', J]
    · rw [indicator_of_notMem (show r ∉ Iio one from h)]
      simp only [he, axialTest, hs, ite_eq_right h, lintegral_zero]
  have hmeas : Measurable (fun w : Vel => axialTest F ⟪e, w⟫ (‖w‖ ^ 2)) :=
    (axial_test_measurable hm).comp
      (show Measurable (fun w : Vel => (⟪e, w⟫, ‖w‖ ^ 2)) by fun_prop)
  have hμ : ENNReal.ofReal (4 * π) * (∫⁻ σ, F ⟪e, σ.val⟫ ∂scattering) = J := by
    rw [scattering, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  rw [velocity_lintegral_polar hmeas, mul_assoc, hμ]
  refine (lintegral_congr htest).trans ?_
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.volumeIoiPow_apply_Iio,
    mul_comm J]
  norm_num [one]

/-- Under the normalised angular measure of (1.1), projection onto any
unit axis is uniform on the interval (−1,1). -/
theorem lintegral_scattering_inner {e : Vel} (he : ‖e‖ = 1) {F : ℝ → ℝ≥0∞}
    (hm : Measurable F) :
    (∫⁻ σ, F ⟪e, σ.val⟫ ∂scattering) = ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo (-1) 1, F t := by
  let K := ENNReal.ofReal (1 / 3) * ENNReal.ofReal (4 * π)
  let C := ENNReal.ofReal π * ∫⁻ q in Iio (1 : ℝ), ENNReal.ofReal (Real.sqrt q)
  have h (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
      K * (∫⁻ σ, G ⟪e, σ.val⟫ ∂scattering) = C * ∫⁻ t in Ioo (-1) 1, G t :=
    (axial_test_polar e hG).symm.trans (axial_test_cylinder he hG)
  have hk : K = C * 2 := by
    have h₁ := h (fun _ => 1) measurable_const
    rw [lintegral_one, measure_univ, mul_one, setLIntegral_one, Real.volume_Ioo,
      show 1 - (-1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat] at h₁
    exact h₁
  apply (ENNReal.mul_right_inj (show K ≠ 0 by unfold K; positivity)
    (show K ≠ ∞ by unfold K; finiteness)).mp
  rw [h F hm, hk, mul_assoc C, ← mul_assoc (2 : ℝ≥0∞), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (1 / 2 : ℝ) = 1 by norm_num,
    ENNReal.ofReal_one, one_mul]

end BoltzmannBlowup
