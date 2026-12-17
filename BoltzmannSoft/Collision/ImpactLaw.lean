module

public import BoltzmannSoft.Collision.AxialLaw
public import BoltzmannSoft.Collision.ImpactCosine
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Impact representation of a scattering direction

The impact-direction change in §1.3 for `eq:be` (1.1) is a change
of measure on the whole sphere. The reflected relative velocity
`impactDirection` has the required cosine and is equivariant under
rotations about the incoming axis. Hence `impact_direction_law` identifies
the full measure, and `integral_impact_direction` applies to arbitrary
measurable test functions of the outgoing direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- Reflect the incoming unit relative velocity in the hyperplane
normal to the impact direction. -/
def impactDirection (e : Vel) (ω : Dir) : Vel :=
  e - (2 * ⟪e,ω.val⟫) • ω.val

/-- Weight of the impact direction relative to normalised surface measure. -/
def impactJacobian (e : Vel) (ω : Dir) : ℝ≥0∞ := ENNReal.ofReal (2 * |⟪e,ω.val⟫|)

/-- The impact map and its Jacobian are Borel functions. -/
theorem impactDirection_measurable (e : Vel) : Measurable (impactDirection e) := by
  unfold impactDirection
  fun_prop

/-- Measurability of the density in the impact variables. -/
theorem impactJacobian_measurable (e : Vel) : Measurable (impactJacobian e) := by
  unfold impactJacobian
  fun_prop

/-- The reflection preserves the length of every incoming vector. -/
theorem impactDirection_norm (e : Vel) (ω : Dir) : ‖impactDirection e ω‖ = ‖e‖ := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using ω.property
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [impactDirection,norm_sub_sq_real,real_inner_smul_right,norm_smul,hω,
    mul_one,Real.norm_eq_abs,sq_abs]
  ring

/-- The axial projection of the reflected vector is the scattering cosine. -/
theorem impactDirection_cosine {e : Vel} (he : ‖e‖ = 1) (ω : Dir) :
    ⟪e,impactDirection e ω⟫ = impactCosine ⟪e,ω.val⟫ := by
  rw [impactDirection,inner_sub_right,real_inner_self_eq_norm_sq,he,
    real_inner_smul_right,impactCosine]
  ring

private theorem impact_lintegral (e : Vel) {F : Vel → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ x, F x ∂(scattering.withDensity (impactJacobian e)).map (impactDirection e)) =
      ∫⁻ ω, impactJacobian e ω * F (impactDirection e ω) ∂scattering := by
  rw [lintegral_map hm (impactDirection_measurable e)]
  exact lintegral_withDensity_eq_lintegral_mul _ (impactJacobian_measurable e)
    (hm.comp (impactDirection_measurable e))

private theorem impact_rotation {e : Vel} (R : Vel ≃ₗᵢ[ℝ] Vel) (hR : R e = e) :
    MeasurePreserving R
      ((scattering.withDensity (impactJacobian e)).map (impactDirection e))
      ((scattering.withDensity (impactJacobian e)).map (impactDirection e)) := by
  refine ⟨R.continuous.measurable,Measure.ext_of_lintegral _ fun F hm => ?_⟩
  rw [lintegral_map hm R.continuous.measurable,impact_lintegral e (show Measurable (fun x => F (R x)) from hm.comp R.continuous.measurable),
    impact_lintegral e hm]
  have hg : Measurable (fun ω => impactJacobian e ω * F (impactDirection e ω)) :=
    (impactJacobian_measurable e).mul (hm.comp (impactDirection_measurable e))
  rw [← (rotateDir_preserving R).lintegral_comp hg]
  refine lintegral_congr fun ω => ?_
  have h := R.inner_map_map e ω.val
  rw [hR] at h
  simp only [impactJacobian,impactDirection,
    show (rotateDir R ω).val = R ω.val from rfl,h,map_sub,map_smul,hR]

private theorem sphere_rotation (R : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving R (scattering.map (fun σ : Dir => σ.val))
      (scattering.map (fun σ : Dir => σ.val)) := by
  refine ⟨R.continuous.measurable,Measure.ext_of_lintegral _ fun F hm => ?_⟩
  rw [lintegral_map hm R.continuous.measurable,
    lintegral_map (show Measurable (fun x => F (R x)) from hm.comp R.continuous.measurable) measurable_subtype_coe,
    lintegral_map hm measurable_subtype_coe]
  exact (rotateDir_preserving R).lintegral_comp (hm.comp measurable_subtype_coe)

/-- The full change of angular measure, before inserting a particular
cutoff law or multiplying by the outgoing velocity factors. -/
theorem impact_direction_law {e : Vel} (he : ‖e‖ = 1) :
    (scattering.withDensity (impactJacobian e)).map (impactDirection e) =
      scattering.map (fun σ : Dir => σ.val) := by
  have : IsProbabilityMeasure (scattering.withDensity (impactJacobian e)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [impactJacobian,mul_one,lintegral_one,measure_univ] using
      lintegral_impact_cosine he (F := fun _ => 1) measurable_const
  refine axial_law_unique he (fun R hR => impact_rotation R hR)
    (fun R _ => sphere_rotation R) ?_ ?_ ?_
  · rw [ae_map_iff (impactDirection_measurable e).aemeasurable (by measurability)]
    exact Eventually.of_forall fun ω => (impactDirection_norm e ω).trans he
  · rw [ae_map_iff measurable_subtype_coe.aemeasurable (by measurability)]
    exact Eventually.of_forall fun σ => by
      simpa only [Metric.mem_sphere,dist_zero_right] using σ.property
  · refine Measure.ext_of_lintegral _ fun F hm => ?_
    have hp : Measurable (fun x => ⟪e,x⟫) := by fun_prop
    rw [lintegral_map hm hp,lintegral_map hm hp,impact_lintegral e (show Measurable (fun x => F ⟪e,x⟫) from hm.comp hp),
      lintegral_map (show Measurable (fun x => F ⟪e,x⟫) from hm.comp hp) measurable_subtype_coe]
    simp only [impactDirection_cosine he,impactJacobian]
    exact lintegral_impact_cosine he hm

/-- Angular change of variables for arbitrary nonnegative measurable
tests, including infinite integrals. -/
theorem lintegral_impact_direction {e : Vel} (he : ‖e‖ = 1)
    {F : Vel → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (2 * |⟪e,ω.val⟫|) * F (impactDirection e ω) ∂scattering) =
      ∫⁻ σ, F σ.val ∂scattering := by
  have h := impact_lintegral e hm
  rw [impact_direction_law he,lintegral_map hm measurable_subtype_coe] at h
  exact h.symm

/-- Change of angular variable in a real-valued collision integral. -/
theorem integral_impact_direction {e : Vel} (he : ‖e‖ = 1)
    {F : Vel → ℝ} (hm : Measurable F) :
    (∫ ω, 2 * |⟪e,ω.val⟫| * F (impactDirection e ω) ∂scattering) =
      ∫ σ, F σ.val ∂scattering := by
  have h := congrArg (fun m : Measure Vel => ∫ x, F x ∂m) (impact_direction_law he)
  change (∫ x, F x ∂(scattering.withDensity (impactJacobian e)).map (impactDirection e)) =
    ∫ x, F x ∂scattering.map (fun σ : Dir => σ.val) at h
  rw [integral_map (impactDirection_measurable e).aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (impactJacobian_measurable e)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [impactJacobian,ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (abs_nonneg _)),smul_eq_mul] using h

end BoltzmannSoft
