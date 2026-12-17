module

public import BoltzmannSoft.Angular.Sphere
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Randomising the direction of an isotropic vector

Section 2.1, `eq:shell` (2.2) and `eq:shift` (2.3). For any finite
rotation-invariant measure, `lintegral_radial_average` permits replacing the
direction by an independent uniform sample without changing the law. Equality of
characteristic functions avoids having to choose rotations measurably or construct
conditional distributions. The proof works in both dimensions of the paper.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace BoltzmannSoft.Isotropy

variable {n : ℕ}
local notation "E" => Space n
local notation "U" => Direction n

private theorem charFun_invariant {μ : Measure E}
    (h : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving R μ μ)
    {u t : E} (he : ‖u‖ = ‖t‖) : charFun μ u = charFun μ t := by
  obtain ⟨R, hR⟩ := exists_orthogonal_map he
  rw [charFun_apply, charFun_apply, ← (h R).integral_comp
    R.toMeasurableEquiv.measurableEmbedding (fun x => Complex.exp (⟪x, t⟫ * Complex.I))]
  simp only [← hR, R.inner_map_map]

variable {ν : Measure (Direction n)}
variable (hν : ∀ R : Space n ≃ₗᵢ[ℝ] Space n, MeasurePreserving (rotateDir R) ν ν)

include hν

private theorem spherical_interchange (x t : E) :
    (∫ ω : U, Complex.exp (⟪‖x‖ • ω.val, t⟫ * Complex.I) ∂ν) =
    ∫ ω : U, Complex.exp (⟪x, ‖t‖ • ω.val⟫ * Complex.I) ∂ν := by
  have he : ‖‖x‖ • t‖ = ‖‖t‖ • x‖ := by
    simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm ‖x‖]
  obtain ⟨R, hR⟩ := exists_orthogonal_map he
  rw [← (hν R).integral_comp (rotateDirEquiv R).measurableEmbedding
    (fun ω : U => Complex.exp (⟪x, ‖t‖ • ω.val⟫ * Complex.I))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h : ⟪‖x‖ • ω.val, t⟫ = ⟪x, ‖t‖ • (rotateDir R ω).val⟫ := by
    change ⟪‖x‖ • ω.val, t⟫ = ⟪x, ‖t‖ • R ω.val⟫
    calc
      _ = ⟪ω.val, ‖x‖ • t⟫ := by rw [real_inner_smul_left, real_inner_smul_right]
      _ = ⟪R ω.val, ‖t‖ • x⟫ := by rw [← hR, R.inner_map_map]
      _ = _ := by rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm x]
  dsimp only
  rw [h]

variable [IsProbabilityMeasure ν]

private theorem randomise_direction {μ : Measure E} [IsFiniteMeasure μ]
    (h : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving R μ μ) :
    (μ.prod ν).map (fun z : E × U => ‖z.1‖ • z.2.val) = μ := by
  apply Measure.ext_of_charFun
  funext t
  let W : E × U → E := fun z => ‖z.1‖ • z.2.val
  have hW : Measurable W := by unfold W; fun_prop
  have hi : Integrable (fun z : E × U => Complex.exp (⟪W z, t⟫ * Complex.I))
      (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold W; fun_prop) (ae_of_all _ fun z => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hj : Integrable (Function.uncurry fun (x : E) (ω : U) =>
      Complex.exp (⟪x, ‖t‖ • ω.val⟫ * Complex.I)) (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun z => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFun_apply, integral_map hW.aemeasurable (by fun_prop), integral_prod _ hi]
  simp only [W, spherical_interchange hν]
  rw [integral_integral_swap hj]
  refine integral_eq_const (ae_of_all _ fun ω => ?_)
  apply charFun_invariant h
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  rw [norm_smul, hω, Real.norm_of_nonneg (norm_nonneg _), mul_one]

/-- A finite invariant measure can be integrated by first sampling the
length and then choosing a direction independently. This includes a
possible atom at the origin. -/
theorem lintegral_radial_average {μ : Measure E} [IsFiniteMeasure μ]
    (h : ∀ R : E ≃ₗᵢ[ℝ] E, MeasurePreserving R μ μ)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂μ) = ∫⁻ x, ∫⁻ ω, F (‖x‖ • ω.val) ∂ν ∂μ := by
  have hm : Measurable (fun z : E × U => ‖z.1‖ • z.2.val) := by fun_prop
  conv_lhs => rw [← randomise_direction hν h]
  rw [lintegral_map hF hm]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

end BoltzmannSoft.Isotropy
