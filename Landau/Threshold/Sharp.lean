module

public import Landau.Threshold.Endpoint

/-!
# Sharpness of the threshold for the initial family

For every positive amplitude the datum has finite energy but infinite
large-velocity free coefficient. Its homogeneous spatial Sobolev seminorm
in L² of velocity is finite at precisely the nonnegative orders σ ≤ 2.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real FourierTransform
open scoped SchwartzMap ENNReal
namespace Landau.Threshold

variable {ε σ : ℝ}

/-- Absolute square integrability of the datum, by the same majorant as
for its second derivatives. -/
theorem input_square (ε : ℝ) : Integrable (fun q => input ε q ^ 2) := by
  have hc : Continuous (input ε) := (datum_analytic ε).continuous
  refine (endpointMajorant_integrable.const_mul (ε ^ 2)).mono'
    (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), input, datum, mul_pow, endpointMajorant]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
  have hp := (P_pos (q.1 + q.2) q.2).le
  exact pow_le_pow_left₀ hp (le_mul_of_one_le_right hp
    (one_le_pow₀ (one_le_D (one_le_bracket q.2)))) _

/-- Plancherel without the Laplacian gives the order-zero integral. -/
theorem zeroth_section (hε : 0 < ε) (v : Vel) :
    Integrable (fun ξ => sobolevDensity 0 (input ε) (ξ, v)) ∧
      (∫ ξ, ‖sobolevDensity 0 (input ε) (ξ, v)‖) = ∫ x, input ε (x, v) ^ 2 := by
  let f := inputSchwartz hε v
  have he : (fun ξ => sobolevDensity 0 (input ε) (ξ, v)) = fun ξ => ‖𝓕 f ξ‖ ^ 2 := by
    funext ξ
    simp only [f, sobolevDensity, homSquare, weightedHat, SchwartzMap.fourier_coe,
      inputSchwartz_coe, Real.rpow_zero, one_mul]
  have he' : (fun ξ => ‖sobolevDensity 0 (input ε) (ξ, v)‖) = fun ξ => ‖𝓕 f ξ‖ ^ 2 := by
    funext ξ
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans (congrFun he ξ)
  rw [he, he', SchwartzMap.integral_norm_sq_fourier]
  refine ⟨((𝓕 f).memLp 2).norm.integrable_sq, ?_⟩
  simp only [f, inputSchwartz_coe, spatial, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The high order density is controlled at small frequencies by the order-zero
density and at large frequencies by the order-two density. -/
theorem sobolevDensity_le (hσ : 0 ≤ σ) (hs : σ ≤ 2) (F : Phase → ℝ) (p : Phase) :
    ‖sobolevDensity σ F p‖ ≤ sobolevDensity 0 F p + sobolevDensity 2 F p := by
  rw [Real.norm_of_nonneg (show 0 ≤ sobolevDensity σ F p from sq_nonneg _)]
  unfold sobolevDensity homSquare weightedHat
  rcases le_total ‖p.1‖ 1 with h | h
  · refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    rw [Real.rpow_zero]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_one (norm_nonneg _) h hσ) (norm_nonneg _)) _
  · refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h hs) (norm_nonneg _)) _

/-- Exact nonnegative range of the mixed homogeneous Sobolev exponents. -/
theorem input_sobolev_iff (hε : 0 < ε) (hσ : 0 ≤ σ) :
    Integrable (sobolevDensity σ (input ε)) ↔ σ ≤ 2 := by
  have h0 : Integrable (sobolevDensity 0 (input ε)) := by
    refine (integrable_prod_iff' (measurable_input_density 0 ε).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun v => (zeroth_section hε v).1, ?_⟩
    exact (input_square ε).integral_prod_right.congr
      (ae_of_all _ fun v => (zeroth_section hε v).2.symm)
  refine ⟨fun hi => le_of_not_gt fun hs => input_not_higher hε hs hi, fun hs => ?_⟩
  exact (h0.add (input_endpoint hε)).mono' (measurable_input_density σ ε).aestronglyMeasurable
    (ae_of_all _ (sobolevDensity_le hσ hs _))

end Landau.Threshold

namespace Landau
open Threshold

/-- The exponent two is sharp for the data (1.2). Their free coefficient
diverges at all positive amplitudes despite finite energy and the endpoint
mixed homogeneous Sobolev bound. -/
theorem exponent_two_sharp {ε : ℝ} (hε : 0 < ε) :
    Integrable (energyDensity (input ε)) ∧ freeTail (input ε) = ⊤ ∧
    ∀ σ : ℝ, 0 ≤ σ → (Integrable (sobolevDensity σ (input ε)) ↔ σ ≤ 2) :=
  ⟨energy_input hε, freeTail_input hε, fun _ => input_sobolev_iff hε⟩

end Landau
