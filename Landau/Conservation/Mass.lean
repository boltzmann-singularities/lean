module

public import Landau.Conservation.Regular
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Mass of the regularised source

Section 4.1, reaction coefficient in (1.1) (`eq:Landau`). The negative
second divergence of the regularised kernel has the scaling of a
three-dimensional approximate identity. Its mass is computed in polar
coordinates using the primitive `2 (r / √(1 + r²))³`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real

namespace Landau.Conservation

private def primitive (r : ℝ) : ℝ := 2 * (r / √(1 + r ^ 2)) ^ 3

private def radial (r : ℝ) : ℝ := 6 / √(1 + r ^ 2) ^ 5

private theorem radial_nonneg (r : ℝ) : 0 ≤ r ^ 2 * radial r := by
  unfold radial
  positivity

private theorem primitive_deriv (r : ℝ) : HasDerivAt primitive (r ^ 2 * radial r) r := by
  have hp : 0 < 1 + r ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    simpa using! ((hasDerivAt_id' r).pow 2).const_add 1
  have he : HasDerivAt (fun x : ℝ => x / √(1 + x ^ 2)) (1 / √(1 + r ^ 2) ^ 3) r := by
    refine ((hasDerivAt_id' r).div (h.sqrt hp.ne') hs.ne').congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  refine ((he.pow 3).const_mul 2).congr_deriv ?_
  unfold radial
  ring

private theorem primitive_limit : Tendsto primitive atTop (𝓝 2) := by
  have hv : Tendsto (fun r : ℝ => 1 / √(r⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
    have ht := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1).sqrt
    simpa using ht.inv₀ (by simp)
  have h := (hv.pow 3).const_mul 2
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [show r⁻¹ ^ 2 + 1 = (1 + r ^ 2) / r ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hr.le, one_div, inv_div]
  rfl

private theorem source_one_eq : source 1 = fun u => radial ‖u‖ := by
  funext u
  simp only [source, radius, one_pow, mul_one, radial]

/-- Absolute convergence of the unit-scale approximate identity. -/
theorem integrable_source_one : Integrable (source 1) := by
  rw [source_one_eq, integrable_fun_norm_addHaar (volume : Measure Vel) (f := radial),
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  exact integrableOn_Ioi_deriv_of_nonneg' (fun r _ => primitive_deriv r)
    (fun r _ => radial_nonneg r) primitive_limit

/-- The exact Coulomb reaction constant. -/
theorem integral_source_one : (∫ u, source 1 u) = 8 * π := by
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  rw [source_one_eq, integral_fun_norm_addHaar (volume : Measure Vel) radial,
    show Module.finrank ℝ Vel = 3 by simp [Vel], hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => primitive_deriv r)
    (fun r _ => radial_nonneg r) primitive_limit]
  norm_num [primitive]
  ring

/-- Nonnegativity of the radial source. -/
theorem source_nonneg (δ : ℝ) (u : Vel) : 0 ≤ source δ u := by
  unfold source radius
  positivity

/-- The source rescales with the inverse volume factor. -/
theorem source_smul {δ : ℝ} (hδ : 0 < δ) (u : Vel) :
    source δ (δ • u) = (δ ^ 3)⁻¹ * source 1 u := by
  have hr : radius δ (δ • u) = δ * radius 1 u := by
    simp only [radius, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, one_pow]
    rw [show δ ^ 2 + (δ * ‖u‖) ^ 2 = δ ^ 2 * (1 + ‖u‖ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
  rw [source, source, hr, mul_pow]
  have hr₁ := radius_pos zero_lt_one u
  field_simp

end Landau.Conservation
