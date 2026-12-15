module

public import BoltzmannBlowup.Profile.Radial
public import BoltzmannBlowup.Spatial.Profile
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic polar coordinates for the full frequency

For `eq:profile` (2.9), `frequency_polar` changes variables on ‖w‖ > 1.
We retain the relative speed in the angular integral. This avoids the
need to estimate the absolute error in replacing it by the radial speed.
The sphere carries ordinary surface area, with no probability factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannBlowup

/-- Polar coordinates in three dimensions, integrating in the angular
variable first. This form also applies to nonradial functions. -/
theorem velocity_polar {F : Vel → ℝ} (hF : Integrable F) :
    (∫ w, F w) = ∫ r in Ioi (0 : ℝ), r ^ 2 *
      ∫ ω : Ray, F (r • ω.val) ∂(volume : Measure Vel).toSphere := by
  let G := fun p : Ray × Ioi (0 : ℝ) => F ((homeomorphUnitSphereProd Vel).symm p).val
  have hμ := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Vel - 1 = 2 by simp [Vel]] at hμ
  have hG : Integrable G
      ((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) := by
    refine (hμ.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp ?_
    have hi := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : Vel)).compl).mp hF.integrableOn
    simpa only [Function.comp_def, G, Homeomorph.symm_apply_apply] using hi
  have he := hμ.integral_comp (Homeomorph.measurableEmbedding _) G
  have hleft : (∫ w, F w) = ∫ p, G p
      ∂(volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2) := by
    simp only [G, Homeomorph.symm_apply_apply, integral_subtype_comap
      (measurableSet_singleton (0 : Vel)).compl F, restrict_compl_singleton] at he
    exact he
  rw [hleft, integral_prod_symm G hG]
  simp only [G, homeomorphUnitSphereProd_symm_apply_coe, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ 2) •
        ∫ ω : Ray, F (a • ω.val) ∂(volume : Measure Vel).toSphere)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The radius of the exterior region becomes r = τ^(−z), z > 0. -/
theorem exterior_log_integral (g : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    (∫ r in Ioi (1 : ℝ), g r) =
      ∫ z in Ioi (0 : ℝ), Real.log (τ⁻¹) * (τ ^ (-z) * g (τ ^ (-z))) := by
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hτ hτ')
  have he := integral_comp_mul_left_Ioi' (fun x : ℝ => Real.exp x • g (Real.exp x)) 0 hL
  rw [mul_zero, integral_comp_exp_Ioi, Real.exp_zero, smul_eq_mul] at he
  rw [← he, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [smul_eq_mul, Real.rpow_def_of_pos hτ,
    show Real.log (τ⁻¹) * z = Real.log τ * (-z) by rw [Real.log_inv, neg_mul, mul_neg]]

/-- Spherical coordinates and the logarithmic rescaling on the whole
exterior, including the part z > 2. -/
theorem exterior_velocity_integral {F : Vel → ℝ} (hF : Integrable F)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    (∫ w in {w : Vel | 1 < ‖w‖}, F w) =
      ∫ z in Ioi (0 : ℝ), Real.log (τ⁻¹) * (τ ^ (-z) * ((τ ^ (-z)) ^ 2 *
        ∫ ω : Ray, F (radialVelocity z ω.val τ) ∂(volume : Measure Vel).toSphere)) := by
  let S := {w : Vel | 1 < ‖w‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  let g := fun r : ℝ => r ^ 2 *
    ∫ ω : Ray, F (r • ω.val) ∂(volume : Measure Vel).toSphere
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  refine Eq.trans ?_ (exterior_log_integral g hτ hτ')
  rw [← integral_indicator hS, velocity_polar (hF.indicator hS),
    ← inter_eq_self_of_subset_right hsub,
    ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  have hn (ω : Ray) : ‖r • ω.val‖ = r := by
    have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', hω, mul_one]
  by_cases h : 1 < r
  · have hmem (ω : Ray) : r • ω.val ∈ S := by
      change 1 < ‖r • ω.val‖
      rwa [hn]
    simp only [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (hmem _), g]
  · have hnot (ω : Ray) : r • ω.val ∉ S := by
      change ¬1 < ‖r • ω.val‖
      rwa [hn]
    simp only [indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from h),
      indicator_of_notMem (hnot _), integral_zero, mul_zero]

/-- Relative speed divided by the power of the incoming radius. -/
def relativeMultiplier (k : Kernel) (v : Vel) (τ z : ℝ) (ω : Ray) : ℝ :=
  (‖v - radialVelocity z ω.val τ‖ / τ ^ (-z)) ^ k.γ

/-- The complete density in (2.9) with respect to dz dω. -/
def profileRayTerm (k : Kernel) (f : Gas) (d b : ℝ) (j : ℕ) (t : ℝ → ℝ)
    (v : ℝ → Vel) (τ z : ℝ) (ω : Ray) : ℝ :=
  normalisedRay k f d b j t v τ z ω * relativeMultiplier k (v τ) τ z ω *
    rescaledWeight k τ z

private theorem ray_weight_algebra {r U L H d a u : ℝ} (k : Kernel)
    (hr : 0 < r) (hU : 0 < U) (hL : 0 < L) (hH : 0 < H) (hd : 0 < d)
    (ha : 0 ≤ a) :
    L * (r * (r ^ 2 * (a ^ k.γ * u))) / (d * L ^ (1 - 9 / 10 : ℝ)) =
      u / (d * (1 / (U ^ degree k * H ^ (9 / 10 : ℝ)))) * (a / r) ^ k.γ *
        ((r / U) ^ degree k * (L / H) ^ (9 / 10 : ℝ)) := by
  rw [Real.div_rpow ha hr.le, Real.div_rpow hr.le hU.le, Real.div_rpow hL.le hH.le,
    Real.rpow_sub hL, Real.rpow_one, show r ^ degree k = r ^ 3 * r ^ k.γ by
      rw [degree, Real.rpow_add hr, Real.rpow_ofNat]]
  field_simp

/-- Exact change of variables for the normalised exterior contribution
to the collision frequency. No angular or radial tail has been removed. -/
theorem frequency_polar (k : Kernel) (f : Gas) {d τ : ℝ} (hd : 0 < d)
    (hτ : 0 < τ) (hτ' : τ < 1) (b : ℝ) (j : ℕ) (t : ℝ → ℝ) (v : ℝ → Vel)
    (hi : Integrable (fun w : Vel => ‖v τ - w‖ ^ k.γ *
      f (t τ) (parallelPoint b j τ (t τ) (v τ)) w)) :
    (∫ w in {w : Vel | 1 < ‖w‖},
      ‖v τ - w‖ ^ k.γ * f (t τ) (parallelPoint b j τ (t τ) (v τ)) w) / profileScale d τ =
      ∫ z in Ioi (0 : ℝ), ∫ ω : Ray, profileRayTerm k f d b j t v τ z ω
        ∂(volume : Measure Vel).toSphere := by
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hτ hτ')
  rw [exterior_velocity_integral hi hτ hτ', ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hr := Real.rpow_pos_of_pos hτ (-z)
  have hU : 0 < rescaledBracket τ z := by unfold rescaledBracket; positivity
  have hH := Real.log_pos (show 1 < Real.exp 1 + rescaledBracket τ z from
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU))
  have hbr : bracket (radialVelocity z ω.val τ) = rescaledBracket τ z := by
    have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    unfold bracket radialVelocity rescaledBracket
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hω, mul_one]
  unfold profileScale profileRayTerm normalisedRay relativeMultiplier rescaledWeight profile
  rw [hbr]
  exact ray_weight_algebra k hr hU hL hH hd (norm_nonneg _)

end BoltzmannBlowup
