module

public import BoltzmannSoft.Profile.Rescaling
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic polar coordinates in arbitrary finite dimension

Section 2.5. In `eq:profile` (2.10) the Jacobian of the radial substitution and
the singular speed combine to the power p = dim E + γ. This module
provides the change of variables for the entire exterior and the
exact algebraic cancellation for both dimensions considered.

Main declarations `RadialScale.exterior_velocity_integral` and
`RadialScale.ray_weight_algebra`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace BoltzmannSoft.RadialScale

/-- Unit direction equipped with ordinary surface area. -/
abbrev Ray (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The incoming velocity on a fixed radial ray. -/
def velocity (z : ℝ) (ω : E) (τ : ℝ) : E := τ ^ (-z) • ω

/-- The logarithmic radius has the claimed norm on every unit ray. -/
theorem velocity_norm (z : ℝ) (ω : Ray E) {τ : ℝ} (hτ : 0 < τ) :
    ‖velocity z ω.val τ‖ = τ ^ (-z) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hτ _), hω, mul_one]

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] [(volume : Measure E).IsAddHaarMeasure]

/-- Polar coordinates in dimension n + 1, integrating in the angular
variable first. This form also applies to nonradial functions. -/
theorem velocity_polar {n : ℕ} (hn : Module.finrank ℝ E - 1 = n) {F : E → ℝ} (hF : Integrable F) :
    (∫ w, F w) = ∫ r in Ioi (0 : ℝ), r ^ n *
      ∫ ω : Ray E, F (r • ω.val) ∂(volume : Measure E).toSphere := by
  let G := fun p : Ray E × Ioi (0 : ℝ) => F ((homeomorphUnitSphereProd E).symm p).val
  have hμ := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  rw [hn] at hμ
  have hG : Integrable G
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow n)) := by
    refine (hμ.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp ?_
    have hi := (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : E)).compl).mp hF.integrableOn
    simpa only [Function.comp_def, G, Homeomorph.symm_apply_apply] using hi
  have he := hμ.integral_comp (Homeomorph.measurableEmbedding _) G
  have hleft : (∫ w, F w) = ∫ p, G p
      ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow n) := by
    simp only [G, Homeomorph.symm_apply_apply, integral_subtype_comap
      (measurableSet_singleton (0 : E)).compl F, restrict_compl_singleton] at he
    exact he
  rw [hleft, integral_prod_symm G hG]
  simp only [G, homeomorphUnitSphereProd_symm_apply_coe, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a ^ n) •
        ∫ ω : Ray E, F (a • ω.val) ∂(volume : Measure E).toSphere)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt (mem_Ioi.mp hr)) n), smul_eq_mul]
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
theorem exterior_velocity_integral {n : ℕ} (hn : Module.finrank ℝ E - 1 = n)
    {F : E → ℝ} (hF : Integrable F)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    (∫ w in {w : E | 1 < ‖w‖}, F w) =
      ∫ z in Ioi (0 : ℝ), Real.log (τ⁻¹) * (τ ^ (-z) * ((τ ^ (-z)) ^ n *
        ∫ ω : Ray E, F (velocity z ω.val τ) ∂(volume : Measure E).toSphere)) := by
  let S := {w : E | 1 < ‖w‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  let g := fun r : ℝ => r ^ n *
    ∫ ω : Ray E, F (r • ω.val) ∂(volume : Measure E).toSphere
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  refine Eq.trans ?_ (exterior_log_integral g hτ hτ')
  rw [← integral_indicator hS, velocity_polar hn (hF.indicator hS),
    ← inter_eq_self_of_subset_right hsub,
    ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  have hn (ω : Ray E) : ‖r • ω.val‖ = r := by
    have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', hω, mul_one]
  by_cases h : 1 < r
  · have hmem (ω : Ray E) : r • ω.val ∈ S := by
      change 1 < ‖r • ω.val‖
      rwa [hn]
    simp only [indicator_of_mem (mem_Ioi.mpr h), indicator_of_mem (hmem _), g]
  · have hnot (ω : Ray E) : r • ω.val ∉ S := by
      change ¬1 < ‖r • ω.val‖
      rwa [hn]
    simp only [indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from h),
      indicator_of_notMem (hnot _), integral_zero, mul_zero]

/-- Combining the Jacobian and the singular speed leaves the rescaled
weight and the dimensionless relative speed ratio. -/
theorem ray_weight_algebra {r U L H d a u γ p : ℝ} (n : ℕ)
    (hp : p = ((n + 1 : ℕ) : ℝ) + γ)
    (hr : 0 < r) (hU : 0 < U) (hL : 0 < L) (hH : 0 < H) (hd : 0 < d)
    (ha : 0 ≤ a) :
    L * (r * (r ^ n * (a ^ γ * u))) / (d * L ^ (1 - 9 / 10 : ℝ)) =
      u / (d * (1 / (U ^ p * H ^ (9 / 10 : ℝ)))) * (a / r) ^ γ *
        ((r / U) ^ p * (L / H) ^ (9 / 10 : ℝ)) := by
  have he : r ^ p = r ^ n * r * r ^ γ := by
    rw [hp, Real.rpow_add hr, Real.rpow_natCast, pow_succ]
  rw [Real.div_rpow ha hr.le, Real.div_rpow hr.le hU.le, Real.div_rpow hL.le hH.le,
    Real.rpow_sub hL, Real.rpow_one, he]
  field_simp

end BoltzmannSoft.RadialScale
