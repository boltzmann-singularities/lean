module

public import BoltzmannBlowup.Data.GaussianIntegrals
public import BoltzmannBlowup.Data.VelocityBounds
public import BoltzmannBlowup.Sobolev.Hard

/-!
# A numerical constant in the initial phase norm

For Remark 3 (`rem:schwartz`, (1.6), `eq:truncation`), retain the
constants in the §2.1 proof of phase regularity of (1.2), `eq:datum`.
The borderline velocity weight is dominated by the critical logarithm
of exponent 47/40. The partial norms of the sheared datum then give a
bound for the full phase norm independent of the hard potential exponent.

Main declarations `spatial_to_phase_integral`, `phase_shear_energy_bound`
and `datum_phase_norm_uniform`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform

namespace BoltzmannBlowup

/-- Plancherel in velocity preserves the exact spatially weighted energy. -/
theorem spatial_to_phase_integral {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hf : Integrable f (volume.prod volume)) (s : ℝ)
    (hx : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2)
      (volume.prod volume)) :
    (∫ z, (1 + ‖z.1‖ ^ 2) ^ s * ‖phaseFourier f z‖ ^ 2 ∂volume.prod volume) =
      ∫ z, (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2 ∂volume.prod volume := by
  rw [integral_prod _ (spatial_to_phase hm hf s hx), integral_prod _ hx]
  refine integral_congr_ae ?_
  filter_upwards [hx.prod_right_ae] with ξ hξ
  have hpos : 0 < (1 + ‖ξ‖ ^ 2) ^ s := by positivity
  have h₀ : Integrable (fun v => ‖spatialTransform f (ξ, v)‖ ^ 2) := by
    refine (hξ.const_mul (((1 + ‖ξ‖ ^ 2) ^ s)⁻¹)).congr (Eventually.of_forall fun v => ?_)
    exact inv_mul_cancel_left₀ hpos.ne' _
  have he : (∫ η, ‖phaseFourier f (ξ, η)‖ ^ 2) = ∫ v, ‖spatialTransform f (ξ, v)‖ ^ 2 :=
    (slice_plancherel (spatial_transform_integrable hm hf ξ) h₀).2
  simp only [integral_const_mul, he]

private theorem shear_weight_uniform {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 9) (ξ η : Vel) :
    phaseWeight s (ξ, η) ≤ (5 : ℝ) ^ 9 *
      ((1 + ‖ξ‖ ^ 2) ^ s + (1 + ‖η - ξ‖ ^ 2) ^ s) := by
  have hu : ‖η‖ ≤ ‖η - ξ‖ + ‖ξ‖ := by simpa using norm_add_le (η - ξ) ξ
  have hq := pow_le_pow_left₀ (norm_nonneg η) hu 2
  have ht := sq_nonneg (‖η - ξ‖ - ‖ξ‖)
  have h5 : (5 : ℝ) ^ s ≤ (5 : ℝ) ^ 9 := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) hs'
  unfold phaseWeight
  rcases le_total (‖η - ξ‖ ^ 2) (‖ξ‖ ^ 2) with h | h
  · have h₁ : 1 + ‖ξ‖ ^ 2 + ‖η‖ ^ 2 ≤ 5 * (1 + ‖ξ‖ ^ 2) := by nlinarith only [h, hq, ht]
    refine (Real.rpow_le_rpow (by positivity) h₁ hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul h5 (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  · have h₁ : 1 + ‖ξ‖ ^ 2 + ‖η‖ ^ 2 ≤ 5 * (1 + ‖η - ξ‖ ^ 2) := by nlinarith only [h, hq, ht]
    refine (Real.rpow_le_rpow (by positivity) h₁ hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul h5 (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

/-- Quantitative return from (y,v) to (x,v). The right hand side contains
the two separate squared Sobolev norms, with exactly the same order s. -/
theorem phase_shear_energy_bound {f : Vel × Vel → ℂ} (hm : Measurable f)
    (hf : Integrable f (volume.prod volume)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 9)
    (hx : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2)
      (volume.prod volume))
    (hv : Integrable (fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform (f ∘ Prod.swap) z‖ ^ 2)
      (volume.prod volume)) :
    (∫ z, phaseWeight s z * ‖phaseFourier (phaseShear f) z‖ ^ 2 ∂volume.prod volume) ≤
      (5 : ℝ) ^ 9 * ((∫ z, (1 + ‖z.1‖ ^ 2) ^ s * ‖spatialTransform f z‖ ^ 2
        ∂volume.prod volume) + (∫ z, (1 + ‖z.1‖ ^ 2) ^ s *
          ‖spatialTransform (f ∘ Prod.swap) z‖ ^ 2 ∂volume.prod volume)) := by
  let A := fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖phaseFourier f z‖ ^ 2
  let B := fun z => (1 + ‖z.1‖ ^ 2) ^ s * ‖phaseFourier (f ∘ Prod.swap) z‖ ^ 2
  let H := fun z => (5 : ℝ) ^ 9 * (A z + B z.swap)
  have hA : Integrable A (volume.prod volume) := spatial_to_phase hm hf s hx
  have hB : Integrable B (volume.prod volume) :=
    spatial_to_phase (hm.comp measurable_swap) hf.swap s hv
  have hH : Integrable H (volume.prod volume) := (hA.add hB.swap).const_mul _
  have hp := measurePreserving_prod_sub (volume : Measure Vel) volume
  have he := hp.integral_comp (MeasurableEquiv.shearSubRight Vel).measurableEmbedding H
  refine (integral_mono (phase_shear_sobolev hm hf hs hx hv)
    (hp.integrable_comp_of_integrable hH) ?_).trans_eq (he.trans ?_)
  · rintro ⟨ξ, η⟩
    change phaseWeight s (ξ, η) * ‖phaseFourier (phaseShear f) (ξ, η)‖ ^ 2 ≤
      (5 : ℝ) ^ 9 * ((1 + ‖ξ‖ ^ 2) ^ s * ‖phaseFourier f (ξ, η - ξ)‖ ^ 2 +
        (1 + ‖η - ξ‖ ^ 2) ^ s * ‖phaseFourier (f ∘ Prod.swap) (η - ξ, ξ)‖ ^ 2)
    rw [phase_fourier_shear, ← phase_fourier_swap hm hf, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shear_weight_uniform hs hs' ξ η) (sq_nonneg _)
  · unfold H
    rw [integral_const_mul, integral_add hA
      (show Integrable (fun z => B z.swap) (volume.prod volume) from hB.swap), integral_prod_swap B]
    exact congrArg ((5 : ℝ) ^ 9 * ·) (congrArg₂ (· + ·) (spatial_to_phase_integral hm hf s hx)
      (spatial_to_phase_integral (hm.comp measurable_swap) hf.swap s hv))

/-- The spatial estimate of §2.1 has one constant for all admissible kernels. -/
theorem sheared_spatial_sobolev_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d : ℝ),
      (∫ z : Vel × Vel, (1 + ‖z.1‖ ^ 2) ^ sobolevIndex k *
        ‖𝓕 (shearedDatum k d z.2) z.1‖ ^ 2 ∂volume.prod volume) ≤ C * d ^ 2 := by
  let W := fun v : Vel =>
    (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (47 / 40 : ℝ))⁻¹
  have hi : Integrable W := integrable_critical_log (by norm_num)
  have hw : 0 ≤ ∫ v, W v := by
    apply integral_nonneg
    intro v
    have hv := bracket_pos v
    have hl := profile_log_pos v
    unfold W
    positivity
  refine ⟨π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) * ∫ v, W v, by positivity, fun k d => ?_⟩
  have h (v : Vel) : profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3) ≤ W v := by
    have hv := bracket_pos v
    have hl : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (le_add_of_nonneg_right hv.le)
    have hl' := zero_lt_one.trans_le hl
    rw [sobolev_weight_eq]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
        (sobolev_log_power k)) (by positivity))
  refine (sheared_spatial_sobolev_bound k d).trans ?_
  exact (mul_le_mul_of_nonneg_left (integral_mono (sobolev_weight_integrable k) hi h)
    (by positivity)).trans_eq (by ring)

open InitialChain

/-- The full phase norm at the exact critical order is bounded by a numerical
constant times the amplitude, uniformly for 0 ≤ γ ≤ 1. -/
theorem datum_phase_norm_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d : ℝ),
      phaseSobolevNorm (sobolevIndex k) (fun z => datum k d z.1 z.2) ≤ C * |d| := by
  obtain ⟨A, hA, ha⟩ := sheared_spatial_sobolev_uniform
  obtain ⟨B, hB, hb⟩ := sheared_velocity_sobolev_uniform 9
  let C := (5 : ℝ) ^ 9 * (A + B)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun k d => ?_⟩
  let g := fun z : Vel × Vel => sheared k d z.1 z.2
  have hm : Measurable g := (datum_smooth k d).continuous.measurable.comp
    (show Measurable (fun z : Vel × Vel => (z.1 - z.2, z.2)) by fun_prop)
  have hi : Integrable g (volume.prod volume) := by
    apply (integrable_norm_iff hm.aestronglyMeasurable).mp
    simpa only [norm_iteratedFDeriv_zero] using velocity_derivative_L1 k d 0
  have hs : 0 ≤ sobolevIndex k := by linarith only [(sobolev_index_bounds k).1]
  have hs' := (sobolev_index_bounds k).2
  have h := phase_shear_energy_bound hm.complex_ofReal hi.ofReal hs hs'
    (sheared_spatial_sobolev k d) (sheared_velocity_sobolev k d)
  have he : phaseShear (fun z => (g z : ℂ)) = (fun z => (datum k d z.1 z.2 : ℂ)) := by
    funext z
    simp only [phaseShear, g, sheared, add_sub_cancel_right]
  rw [he] at h
  have hv := hb k d (sobolevIndex k) hs (by norm_num; exact hs')
  rw [← Real.sqrt_sq_eq_abs d, ← Real.sqrt_mul hC]
  apply Real.sqrt_le_sqrt
  refine h.trans ?_
  rw [show C * d ^ 2 = (5 : ℝ) ^ 9 * (A * d ^ 2 + B * d ^ 2) by unfold C; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha k d) hv) (by positivity)

end BoltzmannBlowup
