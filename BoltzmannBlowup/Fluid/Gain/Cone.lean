module

public import BoltzmannBlowup.Fluid.Gain.Frame
public import BoltzmannBlowup.Collision.RadialSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From a hemisphere to a plane

Section 4, derivation of `eq:plane` (4.3). We evaluate an extended
integral on the slab of axial coordinates between zero and one twice.
Polar coordinates yield the angular Jacobian. Cartesian coordinates
yield the full plane integral. In particular `hemisphere_integral`
keeps the transverse direction of the faster particle, which is
needed for the spatial localisation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Gain

/-- The half-space Jacobian from the change of incoming velocity at
fixed direction, in normalised axial coordinates. -/
def hemisphere (e : Vel) (a : ℝ) (F : Vel → ℝ≥0∞) (σ : sphere (0 : Vel) 1) : ℝ≥0∞ :=
  if 0 < ⟪e, σ.val⟫ then
    ENNReal.ofReal (4 / ⟪e, σ.val⟫ ^ 2) * F ((a / ⟪e, σ.val⟫) • σ.val - a • e)
  else 0

/-- A homogeneous integrand cut off at unit axial distance. -/
private def slab (e : Vel) (a : ℝ) (F : Vel → ℝ≥0∞) (w : Vel) : ℝ≥0∞ :=
  if ⟪e, w⟫ ∈ Ioo (0 : ℝ) 1 then
    ENNReal.ofReal (4 * ⟪e, w⟫ / ‖w‖) * F ((a / ⟪e, w⟫) • w - a • e)
  else 0

private theorem measurable_slab (e : Vel) (a : ℝ) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    Measurable (slab e a F) := by
  unfold slab
  exact Measurable.ite (MeasurableSet.preimage measurableSet_Ioo (by fun_prop))
    (Measurable.mul (by fun_prop) (hF.comp (by fun_prop))) measurable_const

private theorem slab_ray (e : Vel) (a : ℝ) (F : Vel → ℝ≥0∞)
    (σ : sphere (0 : Vel) 1) :
    (∫⁻ r : Ioi (0 : ℝ), slab e a F (r.val • σ.val) ∂Measure.volumeIoiPow 2) =
      ENNReal.ofReal (1 / 3) * hemisphere e a F σ := by
  let x := ⟪e, σ.val⟫
  have hσ : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  by_cases hx : 0 < x
  · let R : Ioi (0 : ℝ) := ⟨x⁻¹, inv_pos.mpr hx⟩
    let D := ENNReal.ofReal (4 * x) * F ((a / x) • σ.val - a • e)
    have hs (r : Ioi (0 : ℝ)) :
        slab e a F (r.val • σ.val) = (Iio R).indicator (fun _ => D) r := by
      have hr : 0 < r.val := r.property
      have hc : r.val * x ∈ Ioo (0 : ℝ) 1 ↔ r ∈ Iio R := by
        rw [mem_Ioo, and_iff_right (mul_pos hr hx)]
        change _ ↔ r.val < x⁻¹
        rw [← one_div, lt_div_iff₀ hx]
      rw [slab, real_inner_smul_right, norm_smul, hσ, mul_one, Real.norm_of_nonneg hr.le]
      change (if r.val * x ∈ Ioo (0 : ℝ) 1 then _ else _) = _
      by_cases h : r ∈ Iio R
      · rw [ite_eq_left (hc.mpr h), indicator_of_mem h,
          show 4 * (r.val * x) / r.val = 4 * x by field_simp,
          smul_smul, show a / (r.val * x) * r.val = a / x by field_simp]
      · rw [ite_eq_right (mt hc.mp h), indicator_of_notMem h]
    rw [lintegral_congr hs, lintegral_indicator measurableSet_Iio, setLIntegral_const,
      Measure.volumeIoiPow_apply_Iio, hemisphere, ite_eq_left hx]
    change (ENNReal.ofReal (4 * x) * F ((a / x) • σ.val - a • e)) *
      ENNReal.ofReal (x⁻¹ ^ 3 / ((2 : ℕ) + (1 : ℝ))) = _
    rw [mul_right_comm, ← mul_assoc (ENNReal.ofReal (1 / 3)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    have he : 4 * x * (x⁻¹ ^ 3 / ((2 : ℕ) + (1 : ℝ))) = 1 / 3 * (4 / x ^ 2) := by
      norm_num
      field_simp
    rw [he]
  · have hs (r : Ioi (0 : ℝ)) : slab e a F (r.val • σ.val) = 0 := by
      have hn : r.val * ⟪e, σ.val⟫ ∉ Ioo (0 : ℝ) 1 := fun hr =>
        (mul_nonpos_of_nonneg_of_nonpos (le_of_lt r.property) (le_of_not_gt hx)).not_gt hr.1
      rw [slab, real_inner_smul_right, ite_eq_right hn]
    rw [hemisphere, ite_eq_right hx, mul_zero]
    simp only [hs, lintegral_zero]

private theorem slab_polar (e : Vel) (a : ℝ) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, slab e a F w) =
      ENNReal.ofReal (4 * π / 3) * ∫⁻ σ, hemisphere e a F σ ∂scattering := by
  let μ := (volume : Measure Vel).toSphere
  have hs := measurable_slab e a hF
  have hm : Measurable (Function.uncurry (fun (r : Ioi (0 : ℝ)) (σ : sphere (0 : Vel) 1) =>
      slab e a F (r.val • σ.val))) :=
    hs.comp (show Measurable (fun q : Ioi (0 : ℝ) × sphere (0 : Vel) 1 =>
      q.1.val • q.2.val) by fun_prop)
  rw [velocity_lintegral_polar hs, lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [slab_ray]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, scattering, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, show 4 * π / 3 = 1 / 3 * (4 * π) by ring,
    ENNReal.ofReal_mul (by norm_num), mul_assoc (ENNReal.ofReal (1 / 3)),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, mul_one]

/-- The plane kernel occurring after the angular substitution. -/
def planeKernel (a : ℝ) (b : Plane) : ℝ := (√(a ^ 2 + ‖b‖ ^ 2))⁻¹

private theorem slab_coordinate {e : Vel} (P : PlaneFrame e) {a t : ℝ}
    (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) (F : Vel → ℝ≥0∞) (b : Plane) :
    slab e a F (t • e + P.embed b) =
      ENNReal.ofReal (4 * a) * (ENNReal.ofReal (planeKernel a ((a / t) • b)) *
        F (P.embed ((a / t) • b))) := by
  have ht₀ := ht.1
  have hnorm : √(a ^ 2 + ‖(a / t) • b‖ ^ 2) = (a / t) * ‖t • e + P.embed b‖ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, P.norm_sq, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ a / t)]
    field_simp
  rw [slab, P.axial, ite_eq_left ht, smul_add, smul_smul, div_mul_cancel₀ _ ht₀.ne',
    add_sub_cancel_left, ← P.embed.map_smul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), planeKernel, hnorm]
  congr 2
  rw [mul_inv_rev, inv_div]
  field_simp

private theorem slab_slice {e : Vel} (P : PlaneFrame e) {a t : ℝ}
    (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) (F : Vel → ℝ≥0∞) :
    (∫⁻ b, slab e a F (t • e + P.embed b)) = ENNReal.ofReal (t ^ 2) *
      (ENNReal.ofReal (4 / a) *
        ∫⁻ b, ENNReal.ofReal (planeKernel a b) * F (P.embed b)) := by
  have h := div_pos ha ht.1
  rw [lintegral_congr (slab_coordinate P ha ht F),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_dilate volume (fun b => ENNReal.ofReal (planeKernel a b) * F (P.embed b)) h.ne',
    show Module.finrank ℝ Plane = 2 by simp [Plane], abs_of_pos h, inv_div,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have he : 4 * a * (t / a) ^ 2 = t ^ 2 * (4 / a) := by field_simp
  rw [he]

private theorem slab_cartesian {e : Vel} (P : PlaneFrame e) {a : ℝ}
    (ha : 0 < a) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, slab e a F w) = ENNReal.ofReal (4 / (3 * a)) *
      ∫⁻ b, ENNReal.ofReal (planeKernel a b) * F (P.embed b) := by
  let J := ∫⁻ b, ENNReal.ofReal (planeKernel a b) * F (P.embed b)
  have hs (t : ℝ) : (∫⁻ b, slab e a F (t • e + P.embed b)) =
      (Ioo (0 : ℝ) 1).indicator
        (fun s => ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal (4 / a) * J)) t := by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      exact slab_slice P ha ht F
    · rw [indicator_of_notMem ht]
      simp only [slab, P.axial, ite_eq_right ht, lintegral_zero]
  rw [P.lintegral (measurable_slab e a hF), lintegral_congr hs,
    lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by fun_prop),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1
      (ae_of_all _ fun r => sq_nonneg r),
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
    ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
  have he : 1 / 3 * (4 / a) = 4 / (3 * a) := by ring
  rw [← ENNReal.ofReal_mul (by norm_num), he]

/-- The hemisphere integral with the fixed-direction Jacobian is precisely
the weighted area integral over the transverse plane. -/
theorem hemisphere_integral {e : Vel} (P : PlaneFrame e) {a : ℝ} (ha : 0 < a)
    {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ σ, hemisphere e a F σ ∂scattering) =
      ENNReal.ofReal (1 / (π * a)) *
        ∫⁻ b, ENNReal.ofReal (planeKernel a b) * F (P.embed b) := by
  apply (ENNReal.mul_right_inj
    (show ENNReal.ofReal (4 * π / 3) ≠ 0 by positivity) ENNReal.ofReal_ne_top).mp
  rw [← slab_polar e a hF, slab_cartesian P ha hF, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have he : 4 * π / 3 * (1 / (π * a)) = 4 / (3 * a) := by field_simp
  rw [he]

end BoltzmannBlowup.Fluid.Gain
