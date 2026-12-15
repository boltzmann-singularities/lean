module

public import BoltzmannBlowup.Fluid.JointLift.Profile

/-!
# Planar projection and its Jacobian

Orthogonal coordinates along a nonzero frequency k reduce the velocity
integral in `eq:lift` to one integral in the time frequency and a
fixed two-dimensional integral in the transverse direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Plane

open Submodule

/-- Unit normal to the frequency planes when k is nonzero. -/
def normal (k : Vel) := ‖k‖⁻¹ • k

/-- Length of the frequency normal. -/
theorem normal_unit {k : Vel} (hk : k ≠ 0) : ‖normal k‖ = 1 := by
  rw [normal,norm_smul_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

/-- Transverse projection with unit normal e. -/
def project (e : Vel) : Vel →L[ℝ] Vel :=
  ContinuousLinearMap.id ℝ Vel - (innerSL ℝ e).smulRight e

/-- Formula for the orthogonal projection. -/
theorem project_apply (e w : Vel) : project e w = w - ⟪e,w⟫ • e := rfl

/-- Orthogonality to the axial direction. -/
theorem project_perp {e : Vel} (he : ‖e‖ = 1) (w : Vel) : ⟪project e w,e⟫ = 0 := by
  rw [project_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,
    real_inner_comm w]
  ring

/-- Orthogonal splitting of the squared radius. -/
theorem radius {e : Vel} (he : ‖e‖ = 1) (w : Vel) :
    ‖w‖^2 = ⟪e,w⟫^2 + ‖project e w‖^2 := by
  rw [project_apply,norm_sub_sq_real,real_inner_smul_right,real_inner_comm w,
    norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  ring

/-- The normalised primitive as a function of the velocity. -/
def primitive (e w : Vel) := window (‖project e w‖^2)

/-- Smoothness of the velocity primitive. -/
theorem primitive_smooth (e : Vel) : ContDiff ℝ ∞ (primitive e) :=
  window_smooth.comp ((project e).contDiff.norm_sq ℝ)

/-- Differentiation of the transverse primitive gives the profile in (3.1). -/
theorem primitive_deriv {e : Vel} (he : ‖e‖ = 1) (w v : Vel) :
    fderiv ℝ (primitive e) w v = -profile ‖project e w‖ * ⟪project e w,v⟫ := by
  have h := ((window_smooth.differentiable (by simp)) (‖project e w‖^2)).hasDerivAt
    |>.comp_hasFDerivAt w (project e).hasFDerivAt.norm_sq
  have hh : ⟪project e w,project e v⟫ = ⟪project e w,v⟫ := by
    rw [project_apply e v,inner_sub_right,real_inner_smul_right,project_perp he]
    ring
  change HasFDerivAt (primitive e) _ w at h
  rw [h.fderiv,profile_of_nonneg (norm_nonneg _)]
  simp [two_smul,hh]
  ring

/-- Measure-preserving orthonormal coordinates along a frequency direction. -/
theorem frame (e : Vel) (he : ‖e‖ = 1) :
    ∃ L : Vel ≃ᵐ ℝ × Disc, MeasurePreserving L ∧
      ∀ w, (L w).1 = ⟪e,w⟫ ∧ ‖(L w).2‖ = ‖project e w‖ := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let K : Submodule ℝ Vel := ℝ ∙ e
  let l : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton e he
  let _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  let p : ↥Kᗮ ≃ₗᵢ[ℝ] Disc :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hn).repr
  let L : Vel ≃ᵐ ℝ × Disc :=
    K.orthogonalDecomposition.toMeasurableEquiv.trans
      ((MeasurableEquiv.toLp 2 (K × Kᗮ)).symm.trans
        (MeasurableEquiv.prodCongr l.symm.toMeasurableEquiv p.toMeasurableEquiv))
  have hL : MeasurePreserving L :=
    K.orthogonalDecomposition.measurePreserving.trans
      ((WithLp.volume_preserving_ofLp K Kᗮ).trans
        (l.symm.measurePreserving.prod p.measurePreserving))
  refine ⟨L,hL,fun w => ⟨?_,?_⟩⟩
  · change l.symm (WithLp.ofLp (K.orthogonalDecomposition w)).1 = _
    rw [K.orthogonalDecomposition_apply]
    apply l.symm_apply_eq.mpr
    exact Subtype.ext (starProjection_unit_singleton ℝ he w)
  · change ‖p (WithLp.ofLp (K.orthogonalDecomposition w)).2‖ = _
    rw [p.norm_map,K.orthogonalDecomposition_apply]
    change ‖Kᗮ.starProjection w‖ = _
    rw [starProjection_orthogonal_val]
    have hp : K.starProjection w = ⟪e,w⟫ • e := starProjection_unit_singleton ℝ he w
    rw [hp,project_apply]

/-- The transverse primitive has the same unit integral on every plane. -/
theorem axial_integral {e : Vel} (he : ‖e‖ = 1) (g : ℝ → ℂ) :
    (∫ w, primitive e w • g ⟪e,w⟫) = ∫ x, g x := by
  obtain ⟨L,hL,h⟩ := frame e he
  let F := fun p : ℝ × Disc => window (‖p.2‖^2) • g p.1
  have heq (w : Vel) : F (L w) = primitive e w • g ⟪e,w⟫ := by
    simp only [F,(h w).1,(h w).2,primitive]
  simp_rw [← heq]
  rw [hL.integral_comp L.measurableEmbedding F,Measure.volume_eq_prod ℝ Disc,← integral_prod_swap]
  change (∫ z : Disc × ℝ, window (‖z.1‖^2) • g z.2 ∂volume.prod volume) = _
  rw [integral_prod_smul (fun x : Disc => window (‖x‖^2)) g,window_integral,one_smul]

/-- The plane formula with the full velocity scaling and axial Jacobian. -/
theorem scaled_integral {k : Vel} (hk : k ≠ 0) {K : ℝ} (hK : 0 < K) (g : ℝ → ℂ) :
    (∫ z, primitive (normal k) (K⁻¹ • z) • g ⟪k,z⟫) = (K^2 / ‖k‖) • ∫ x, g x := by
  have hp := norm_pos_iff.mpr hk
  let f := fun x : ℝ => g (K * ‖k‖ * x)
  have he (z : Vel) : g ⟪k,z⟫ = f ⟪normal k,K⁻¹ • z⟫ := by
    unfold f normal
    rw [real_inner_smul_right,real_inner_smul_left]
    congr 1
    field_simp
  simp_rw [he]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun w => primitive (normal k) w • f ⟪normal k,w⟫) hK.le,
    axial_integral (normal_unit hk),Measure.integral_comp_mul_left g (K * ‖k‖),
    abs_of_pos (by positivity : 0 < (K * ‖k‖)⁻¹),smul_smul,
    show Module.finrank ℝ Vel = 3 by simp [Vel]]
  congr 1
  field_simp

end Plane

end BoltzmannBlowup.Fluid.JointLift
