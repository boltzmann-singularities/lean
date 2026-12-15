module

public import BoltzmannBlowup.Fluid.LerayEntropy.Transverse

/-!
# Latitude and transverse angle in the scattering integral

For the three-dimensional reflection kernel of Remark 4,
`sec:conclude`, the cosine of the angle with any fixed axis is
uniform on the interval from minus one to one. Resampling the
remaining transverse angle gives the full disintegration formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

private def lift (H : Vel → ℝ≥0∞) (v : Vel) :=
  if ‖v‖ < 1 then H (‖v‖⁻¹ • v) else 0

private theorem lift_meas {H : Vel → ℝ≥0∞} (hH : Measurable H) :
    Measurable (lift H) :=
  (hH.comp (show Measurable (fun v : Vel => ‖v‖⁻¹ • v) by fun_prop)).ite
    (measurableSet_lt measurable_norm measurable_const) measurable_const

private def factor := ENNReal.ofReal (1/3) * ENNReal.ofReal (4*π)

private theorem lift_integral {H : Vel → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ v, lift H v) = factor * (∫⁻ σ, H σ.val ∂scattering) := by
  let one : Ioi (0 : ℝ) := ⟨1,zero_lt_one⟩
  let μ := (volume : Measure Vel).toSphere
  let J := ∫⁻ σ, H σ.val ∂μ
  have he (r : Ioi (0 : ℝ)) : (∫⁻ σ, lift H (r.val • σ.val) ∂μ) =
      (Iio one).indicator (fun _ => J) r := by
    have hr : 0 < r.val := r.property
    have hn (σ : sphere (0:Vel) 1) : ‖r.val • σ.val‖ = r.val := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,
        show ‖σ.val‖ = 1 by simpa only [mem_sphere,dist_zero_right] using σ.property,mul_one]
    by_cases hs : r.val < 1
    · rw [indicator_of_mem (show r ∈ Iio one from hs)]
      simp only [lift,hn,hs,ite_true,inv_smul_smul₀ hr.ne',J]
    · rw [indicator_of_notMem (show r ∉ Iio one from hs)]
      simp only [lift,hn,hs,ite_false,lintegral_zero]
  rw [velocity_lintegral_polar (lift_meas hH)]
  refine (lintegral_congr he).trans ?_
  rw [lintegral_indicator measurableSet_Iio,setLIntegral_const,
    Measure.volumeIoiPow_apply_Iio,factor,mul_assoc,scattering,lintegral_smul_measure,
    smul_eq_mul,← mul_assoc (ENNReal.ofReal (4 * π)), ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,one_mul,mul_comm J]
  norm_num [one,J,μ]

variable {e : Vel} {H : Vel → ℝ≥0∞}

/-- The scattering law is invariant under transverse resampling. -/
theorem redraw_scattering (he : ‖e‖ = 1) (hH : Measurable H) :
    (∫⁻ σ, ∫⁻ ω, H (redraw e σ.val ω) ∂circleArea e ∂scattering) =
      circleArea e univ * ∫⁻ σ, H σ.val ∂scattering := by
  let G (v : Vel) := ∫⁻ ω, H (redraw e v ω) ∂circleArea e
  have hm : Measurable G :=
    (hH.comp (redraw_continuous e).measurable).lintegral_prod_right'
  have hl (v : Vel) : lift G v = ∫⁻ ω, lift H (redraw e v ω) ∂circleArea e := by
    by_cases hv : ‖v‖ < 1
    · simp only [lift,redraw_norm,hv,ite_true,G,redraw_smul v _ (inv_nonneg.mpr (norm_nonneg v))]
    · simp only [lift,redraw_norm,hv,ite_false,lintegral_zero]
  apply (ENNReal.mul_right_inj (show factor ≠ 0 by unfold factor; positivity)
    (show factor ≠ ∞ by unfold factor; finiteness)).mp
  change factor * (∫⁻ σ, G σ.val ∂scattering) = _
  rw [← lift_integral hm, mul_left_comm factor, ← lift_integral hH]
  simp_rw [hl]
  exact redraw_volume he (lift_meas hH)

/-- Spherical point at a prescribed cosine and transverse direction. -/
def latitude (e : Vel) (t : ℝ) (ω : Circle e) : Vel :=
  t • e + Real.sqrt (1 - t^2) • (ω.val : Vel)

/-- This parameterization is continuous, including the two poles. -/
theorem latitude_continuous (e : Vel) :
    Continuous (fun p : ℝ × Circle e => latitude e p.1 p.2) := by
  unfold latitude
  fun_prop

private theorem redraw_eq (he : ‖e‖ = 1) (σ : sphere (0:Vel) 1) (ω : Circle e) :
    redraw e σ.val ω = latitude e ⟪e,σ.val⟫ ω := by
  have hd := (ℝ ∙ e).norm_sq_eq_add_norm_sq_starProjection σ.val
  rw [show ‖σ.val‖ = 1 by simpa only [mem_sphere,dist_zero_right] using σ.property,
    starProjection_unit_singleton ℝ he,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,one_pow] at hd
  rw [redraw,latitude,starProjection_unit_singleton ℝ he,
    show 1 - ⟪e,σ.val⟫^2 = ‖(plane e).starProjection σ.val‖^2 by
      unfold plane; linarith only [hd],
    Real.sqrt_sq (norm_nonneg _)]

/-- The scattering measure in cosine and transverse circular coordinates. -/
theorem scattering_latitude (he : ‖e‖ = 1) (hH : Measurable H) :
    circleArea e univ * (∫⁻ σ, H σ.val ∂scattering) =
      ENNReal.ofReal (1/2) * ∫⁻ t in Ioo (-1:ℝ) 1,
        ∫⁻ ω, H (latitude e t ω) ∂circleArea e := by
  rw [← redraw_scattering he hH]
  simp_rw [redraw_eq he]
  exact lintegral_scattering_inner he
    ((hH.comp (latitude_continuous e).measurable).lintegral_prod_right')
end BoltzmannBlowup.Fluid.Reflection
