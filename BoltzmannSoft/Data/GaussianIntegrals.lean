module

public import BoltzmannSoft.Data.Fourier

/-!
# Integrated Gaussian estimates for the initial datum

In §1.2, before Theorem 1 (`theo:main`), the spatial integral
of the datum (1.2), `eq:datum`, is comparable to the amplitude times
the profile times the reciprocal cube of the width. We give both
constants. For the upper estimate after `eq:sob` (1.4), through order
nine the Gaussian majorant of the weighted Fourier density gives the constant
π³(2π)^(3/2), uniformly in the kernel and amplitude.

The main results are `datum_spatial_integral_bounds`,
`sheared_spatial_slice_bound_of_order` (also used in §1.3) and
`sheared_spatial_sobolev_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform Real

namespace BoltzmannSoft

/-- The exact integral in position of the datum (1.2) at a fixed velocity. -/
theorem datum_spatial_integral (k : Kernel) (d : ℝ) (v : Vel) :
    (∫ x, datum k d x v) =
      d * profile k v * (π / (1 + width k v ^ 2)) ^ (3 / 2 : ℝ) := by
  let b := 1 + width k v ^ 2
  have hb : 0 < b := by unfold b; positivity
  let G := fun z : Vel => Real.exp (-b * ‖z‖ ^ 2)
  have he (x : Vel) : datum k d x v = d * profile k v * G (x + v) := by
    simp only [datum, G, b, neg_mul]
  simp_rw [he]
  rw [integral_const_mul, integral_add_right_eq_self G v]
  unfold G
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  norm_num [b]

/-- The factor D(V)⁻³ in §1.2 is sharp up to universal numerical constants,
including at velocity zero. -/
theorem datum_spatial_integral_bounds (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (v : Vel) :
    d * profile k v * ((π / 2) ^ (3 / 2 : ℝ) * width k v ^ (-3 : ℤ)) ≤
        (∫ x, datum k d x v) ∧
      (∫ x, datum k d x v) ≤
        d * profile k v * (π ^ (3 / 2 : ℝ) * width k v ^ (-3 : ℤ)) := by
  have hV : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hL : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (zero_le_one.trans hV))
  have hD : 1 ≤ width k v := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hV (by linarith only [(width_range k).1] : 0 ≤ widthExponent k))
    (Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 24))
  have hp := width_pos k v
  have scale (c : ℝ) (hc : 0 ≤ c) : (c / width k v ^ 2) ^ (3 / 2 : ℝ) =
      c ^ (3 / 2 : ℝ) * width k v ^ (-3 : ℤ) := by
    rw [Real.div_rpow hc (sq_nonneg _), ← Real.rpow_ofNat (width k v) 2,
      ← Real.rpow_mul hp.le, show (2 : ℝ) * (3 / 2) = 3 by norm_num, Real.rpow_ofNat,
      div_eq_mul_inv]
    norm_num
  have hdp := mul_nonneg hd (profile_pos k v).le
  rw [datum_spatial_integral, ← scale (π / 2) (by positivity), ← scale π Real.pi_pos.le]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hdp
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_div]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by linarith only [one_le_pow₀ hD (n := 2)])
  · apply mul_le_mul_of_nonneg_left _ hdp
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (le_add_of_nonneg_left zero_le_one)) (by norm_num)

/-- Integral of the rescaled Gaussian in the estimates of §§1.2 and 1.3. -/
theorem spatial_half_gaussian_integral :
    (∫ ξ : Vel, Real.exp (-(‖ξ‖ ^ 2) / 2)) = (2 * π) ^ (3 / 2 : ℝ) := by
  have he (ξ : Vel) : -(‖ξ‖ ^ 2) / 2 = -(1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by ring
  simp_rw [he]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1/2),
    show Module.finrank ℝ Vel = 3 by simp [Vel], show π / (1 / 2) = 2 * π by ring]
  norm_num

/-- The weighted integral in the spatial frequency at one velocity.
Scaling by D(V) gains exactly three powers in dimension three. -/
theorem sheared_spatial_slice_bound_of_order (k : Kernel) (d : ℝ) (v : Vel)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₉ : s ≤ 9) :
    Integrable (fun ξ : Vel => (1 + ‖ξ‖ ^ 2) ^ s *
      ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2) ∧
    (∫ ξ : Vel, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2) ≤
      d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) *
        (profile k v ^ 2 * width k v ^ (2 * s - 3)) := by
  let A := d ^ 2 * π ^ 3 * (profile k v ^ 2 * width k v ^ (2 * s - 6))
  let G := fun ξ : Vel => Real.exp (-(‖ξ‖ ^ 2) / 2)
  have hG : (∫ ξ, G ξ) = (2 * π) ^ (3 / 2 : ℝ) := spatial_half_gaussian_integral
  have hi : Integrable G := by
    by_contra h
    rw [integral_undef h] at hG
    exact (show 0 < (2 * π) ^ (3 / 2 : ℝ) by positivity).ne hG
  have hD := width_pos k v
  have hj := ((integrable_comp_smul_iff volume G (inv_ne_zero hD.ne')).2 hi).const_mul A
  have hs : Integrable (fun ξ : Vel => (1 + ‖ξ‖ ^ 2) ^ s *
      ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2) := by
    refine hj.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · simp only [sheared_fourier_sq]
      fun_prop
    · rw [Real.norm_of_nonneg (by positivity)]
      exact sheared_fourier_bound_of_order k d v ξ hs₀ hs₉
  refine ⟨hs, (integral_mono hs hj (fun ξ => sheared_fourier_bound_of_order k d v ξ hs₀ hs₉)).trans_eq ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume G,
    show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul, abs_of_pos (pow_pos hD 3), hG]
  have he : width k v ^ (2 * s - 3) =
      width k v ^ (2 * s - 6) * width k v ^ 3 := by
    rw [← Real.rpow_ofNat (width k v) 3, ← Real.rpow_add hD]
    congr 1
    ring
  rw [he]
  unfold A
  ring

/-- Spatial frequency integral at the critical Sobolev order s* from §1.2. -/
theorem sheared_spatial_slice_bound (k : Kernel) (d : ℝ) (v : Vel) :
    Integrable (fun ξ : Vel => (1 + ‖ξ‖ ^ 2) ^ sobolevIndex k *
      ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2) ∧
    (∫ ξ : Vel, (1 + ‖ξ‖ ^ 2) ^ sobolevIndex k * ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2) ≤
      d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) *
        (profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3)) :=
  sheared_spatial_slice_bound_of_order k d v (by linarith only [(sobolev_index_bounds k).1])
    (by linarith only [(sobolev_index_bounds k).2])

/-- The upper estimate after (1.4) in §1.2. The left side is the squared L²_v H^s_y
norm at the exact real index s* and the right side has a numerical constant. -/
theorem sheared_spatial_sobolev_bound (k : Kernel) (d : ℝ) :
    (∫ z : Vel × Vel, (1 + ‖z.1‖ ^ 2) ^ sobolevIndex k *
        ‖𝓕 (shearedDatum k d z.2) z.1‖ ^ 2 ∂volume.prod volume) ≤
      d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) *
        ∫ v, profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3) := by
  have hi := sheared_spatial_sobolev k d
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  exact integral_mono hi.integral_prod_right
    ((sobolev_weight_integrable k).const_mul _) (fun v => (sheared_spatial_slice_bound k d v).2)

/-- Uniform radial majorant after the spatial Fourier estimate. The volume
element in spherical coordinates supplies the factor ‖v‖². -/
theorem datum_sobolev_radial_bound (k : Kernel) (v : Vel) :
    ‖v‖ ^ 2 * (profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3)) ≤
      (bracket v * Real.log (Real.exp 1 + bracket v) ^ (47/40 : ℝ))⁻¹ := by
  have hp : 0 < bracket v := by unfold bracket; positivity
  have hl : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hp.le)
  have hq := Real.rpow_le_rpow_of_exponent_le hl (sobolev_log_power k)
  have hs : ‖v‖ ^ 2 ≤ bracket v ^ 2 := by
    rw [bracket, Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  have hl' := zero_lt_one.trans_le hl
  have hu : (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ sobolevLogPower k)⁻¹ ≤
      (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (47/40 : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hq (by positivity))
  rw [sobolev_weight_eq]
  refine (mul_le_mul hs hu (by positivity) (by positivity)).trans_eq ?_
  field_simp

end BoltzmannSoft
