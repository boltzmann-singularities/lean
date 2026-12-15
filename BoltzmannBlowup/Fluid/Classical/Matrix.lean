module

public import BoltzmannBlowup.Fluid.Classical.Reflection

/-!
# Chart identities on the unit sphere

In §5 (`eq:control`) the moving frame must take the transported position
exactly to its translated value. The two reflections realise the rotation
without choosing coordinates depending discontinuously on the position.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace Chart

open scoped InnerProductSpace

variable {e : Vel} (he : ‖e‖ = 1)
include he

/-- For a unit centre the scale is the actual norm of the displaced point. -/
theorem size_eq (d : Vel) : size e d = ‖e + step d‖ := by
  have hs : 1 / 2 ≤ ‖e + step d‖ := by
    linarith only [he, step_le d,
      show ‖e‖ ≤ ‖e + step d‖ + ‖step d‖ by
        simpa only [add_sub_cancel_right] using norm_sub_le (e + step d) (step d)]
  rw [size,safe_eq hs,Real.sqrt_sq (norm_nonneg _)]

/-- The displaced unit vector has norm one. -/
theorem unit_norm (d : Vel) : ‖unit e d‖ = 1 := by
  rw [unit,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (size_pos e d).le),
    ← size_eq he, inv_mul_cancel₀ (size_pos e d).ne']

/-- The bisecting reflection is never singular. -/
theorem bisector_bound (d : Vel) : 1 / 2 ≤ ‖e + unit e d‖ := by
  have hr := size_pos e d
  have h : (size e d + 1) • e = size e d • (e + unit e d) - step d := by
    rw [smul_add, unit, smul_inv_smul₀ hr.ne', add_smul, one_smul]
    abel
  have hb := norm_sub_le (size e d • (e + unit e d)) (step d)
  rw [← h, norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hr.le] at hb
  apply le_of_mul_le_mul_left _ hr
  linarith only [hr,hb,step_le d]

/-- Every matrix in this family is a positive multiple of a linear isometry. -/
theorem similar (d : Vel) :
    ∃ O : Vel ≃ₗᵢ[ℝ] Vel, ∀ w, matrix e d w = size e d • O w := by
  refine ⟨(ℝ ∙ e).reflection.trans (ℝ ∙ (e + unit e d)).reflection, fun w => ?_⟩
  change size e d • mirror (e + unit e d) (mirror e w) = _
  rw [mirror_apply (bisector_bound he d), mirror_apply (show 1 / 2 ≤ ‖e‖ by rw [he]; norm_num)]
  rfl

/-- The matrix acts on the centre by precisely the prescribed displacement. -/
theorem move (d : Vel) : matrix e d e = e + step d := by
  have hu : ‖e‖ = ‖-unit e d‖ := by rw [he,norm_neg,unit_norm he]
  have h := Submodule.reflection_sub hu
  rw [sub_neg_eq_add,Submodule.reflection_orthogonal_apply,neg_inj] at h
  change size e d • mirror (e + unit e d) (mirror e e) = _
  rw [mirror_apply (bisector_bound he d), mirror_apply (show 1 / 2 ≤ ‖e‖ by rw [he]; norm_num),
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self e), h,
    unit, smul_inv_smul₀ (size_pos e d).ne']

/-- At zero displacement the scale is one. -/
theorem size_zero : size e 0 = 1 := by
  have h : step 0 = 0 := step_eq.eq_of_nhds
  rw [size_eq he, h, add_zero, he]

omit he in
private theorem reflection_congr {K L : Submodule ℝ Vel}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.reflection = L.reflection := by
  subst L
  rfl

/-- At zero displacement the matrix is the identity. -/
theorem matrix_zero : matrix e 0 = ContinuousLinearMap.id ℝ Vel := by
  have hz : step 0 = 0 := step_eq.eq_of_nhds
  have hu : unit e 0 = e := by rw [unit,size_zero he,inv_one,one_smul,hz,add_zero]
  have h2 := Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)) e
  rw [two_smul] at h2
  ext w : 1
  change size e 0 • mirror (e + unit e 0) (mirror e w) = w
  rw [mirror_apply (bisector_bound he 0), mirror_apply (show 1 / 2 ≤ ‖e‖ by rw [he]; norm_num),
    size_zero he, one_smul, hu, reflection_congr h2, Submodule.reflection_reflection]

end Chart
end BoltzmannBlowup.Fluid.Classical
