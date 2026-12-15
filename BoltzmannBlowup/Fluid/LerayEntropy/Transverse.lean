module

public import BoltzmannBlowup.Collision.RadialSphere
public import BoltzmannBlowup.Collision.GainSymmetry

/-!
# Uniform transverse directions

To check the reflection kernel in Remark 4 of `sec:conclude`, first
randomize the direction in the plane normal to the relative velocity.
Orthogonal decomposition and planar polar coordinates show that this
leaves volume unchanged. The circle measure here is unnormalized.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

/-- A plane perpendicular to the incoming unit vector. -/
abbrev plane (e : Vel) := (ℝ ∙ e)ᗮ

/-- The transverse circle. -/
abbrev Circle (e : Vel) := ↥(sphere (0 : plane e) 1)

/-- Angular area on the transverse circle. -/
abbrev circleArea (e : Vel) := (volume : Measure (plane e)).toSphere

variable {e : Vel}

private theorem dimension (he : ‖e‖ = 1) : Module.finrank ℝ (plane e) = 2 := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,show Module.finrank ℝ Vel = 3 by simp [Vel]] at h
  unfold plane
  omega

/-- The transverse angular measure has strictly positive mass. -/
theorem circle_pos (he : ‖e‖ = 1) : 0 < circleArea e univ := by
  rw [circleArea,Measure.toSphere_apply_univ,dimension he]
  exact ENNReal.mul_pos (by norm_num)
    (isOpen_ball.measure_pos _ ⟨0,mem_ball_self zero_lt_one⟩).ne'

private theorem polar (he : ‖e‖ = 1) {F : plane e → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ ω, F (r.val • ω.val) ∂circleArea e ∂Measure.volumeIoiPow 1 := by
  let _ : Nontrivial (plane e) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℝ (plane e) by rw [dimension he]; norm_num)
  have hp := (volume : Measure (plane e)).measurePreserving_homeomorphUnitSphereProd
  rw [dimension he,show 2 - 1 = (1 : ℕ) from rfl] at hp
  let G (p : Circle e × Ioi (0 : ℝ)) := F (p.2.val • p.1.val)
  have hm : Measurable G := hF.comp (by fun_prop)
  rw [← lintegral_prod_symm' G hm, ← hp.lintegral_comp hm]
  calc
    _ = ∫⁻ y : ({0}ᶜ : Set (plane e)), F y.val ∂((volume : Measure (plane e)).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
    _ = _ := by
      refine lintegral_congr fun y => ?_
      have h := congrArg Subtype.val ((homeomorphUnitSphereProd (plane e)).symm_apply_apply y)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h
      exact congrArg F h.symm

private theorem radial (he : ‖e‖ = 1) {F : plane e → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : plane e, ∫⁻ ω, F (‖y‖ • ω.val) ∂circleArea e) =
      circleArea e univ * ∫⁻ y, F y := by
  have hm : Measurable (fun p : plane e × Circle e => F (‖p.1‖ • p.2.val)) := hF.comp (by fun_prop)
  rw [polar he (hm.lintegral_prod_right' (ν := circleArea e)),polar he hF,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun r => ?_
  have hω (ω : Circle e) : ‖r.val • ω.val‖ = r.val := by
    rw [norm_smul,Real.norm_of_nonneg (le_of_lt r.property),
      show ‖ω.val‖ = 1 by simpa only [mem_sphere,dist_zero_right] using ω.property,mul_one]
  simp only [hω,lintegral_const,mul_comm (circleArea e univ)]

/-- Replacing just the transverse direction by a fresh unit vector. -/
def redraw (e v : Vel) (ω : Circle e) : Vel :=
  (ℝ ∙ e).starProjection v + ‖(plane e).starProjection v‖ • (ω.val : Vel)

/-- The resampled vector has its original length. -/
theorem redraw_norm (v : Vel) (ω : Circle e) : ‖redraw e v ω‖ = ‖v‖ := by
  have hp : ⟪(ℝ ∙ e).starProjection v, (ω.val : Vel)⟫ = 0 :=
    inner_right_of_mem_orthogonal ((ℝ ∙ e).starProjection_apply v ▸
      ((ℝ ∙ e).orthogonalProjectionOnto v).property) ω.val.property
  have hw : ‖(ω.val : Vel)‖ = 1 := by
    change ‖ω.val‖ = 1
    simpa only [mem_sphere,dist_zero_right] using ω.property
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [redraw,norm_add_sq_real,real_inner_smul_right,hp,norm_smul,
    Real.norm_of_nonneg (norm_nonneg _),hw,mul_one,mul_zero,mul_zero,add_zero]
  exact ((ℝ ∙ e).norm_sq_eq_add_norm_sq_starProjection v).symm

/-- Drawing commutes with nonnegative dilations. -/
theorem redraw_smul (v : Vel) (ω : Circle e) {r : ℝ} (hr : 0 ≤ r) :
    redraw e (r • v) ω = r • redraw e v ω := by
  rw [redraw,redraw,map_smul,map_smul,norm_smul,Real.norm_of_nonneg hr,
    mul_smul,smul_add]

/-- Joint continuity in space and the fresh direction. -/
theorem redraw_continuous (e : Vel) :
    Continuous (fun p : Vel × Circle e => redraw e p.1 p.2) := by
  unfold redraw
  fun_prop

/-- Independent uniform resampling of the transverse direction preserves
Lebesgue integrals, with the mass factor of the unnormalized circle. -/
theorem redraw_volume (he : ‖e‖ = 1) {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, ∫⁻ ω, F (redraw e v ω) ∂circleArea e) =
      circleArea e univ * ∫⁻ v, F v := by
  let K := ℝ ∙ e
  let L (v : Vel) := WithLp.ofLp (K.orthogonalDecomposition v)
  have hl : MeasurePreserving L volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp K Kᗮ).comp K.orthogonalDecomposition.measurePreserving
  let H (p : K × Kᗮ) (ω : Circle e) := F (p.1.val + ‖p.2‖ • (ω.val : Vel))
  let G (p : K × Kᗮ) := F (p.1.val + p.2.val)
  have hm : Measurable (Function.uncurry H) := hF.comp
    (show Measurable (fun p : (K × Kᗮ) × Circle e =>
        p.1.1.val + ‖p.1.2‖ • (p.2.val : Vel)) by fun_prop)
  have hg : Measurable G := hF.comp
    (show Measurable (fun p : K × Kᗮ => p.1.val + p.2.val) by fun_prop)
  have heq (v : Vel) : G (L v) = F v := by
    have h := K.orthogonalDecomposition.symm_apply_apply v
    rw [K.orthogonalDecomposition_symm_apply] at h
    exact congrArg F h
  have hh := hm.lintegral_prod_right' (ν := circleArea e)
  have hL (v : Vel) (ω : Circle e) : F (redraw e v ω) = H (L v) ω := by
    dsimp only [L,H]
    rw [K.orthogonalDecomposition_apply]
    rfl
  simp_rw [hL]
  erw [hl.lintegral_comp hh,← show (∫⁻ p, G p ∂volume.prod volume) = ∫⁻ v, F v by
      rw [← hl.lintegral_comp hg]; simp only [heq],
    lintegral_prod _ hh.aemeasurable, lintegral_prod _ hg.aemeasurable,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun x => ?_
  exact radial he (F := fun y => F (x.val + y.val))
    (hF.comp (show Measurable (fun y : plane e => x.val + y.val) by fun_prop))

end BoltzmannBlowup.Fluid.Reflection
