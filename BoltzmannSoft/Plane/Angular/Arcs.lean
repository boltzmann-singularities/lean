module

public import BoltzmannSoft.Plane.Angular.Rotation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The two exceptional directions have zero circular measure

Remark 4 on dimension two. The planar analogue of §2.5, `eq:gain` (2.9), uses the
circular law directly. Each singleton on the unit circle spans a proper subspace
of the plane, so its cone has zero area. Thus `scattering_cosine_interior` gives
strict interior cosines almost everywhere. Theorem `integral_change_axis` removes
any dependence on the choice of axis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace BoltzmannSoft.Plane

private theorem dir_norm (e : Dir) : ‖e.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using e.property

/-- A single scattering direction has zero circular measure. -/
instance scattering_atomless : NullSingletonClass scattering where
  measure_singleton e := by
    have he := norm_ne_zero_iff.mp ((dir_norm e).trans_ne one_ne_zero)
    let L := Submodule.span ℝ {e.val}
    have hL : L ≠ ⊤ := by
      intro h
      have hd : Module.finrank ℝ L = 1 := finrank_span_singleton he
      rw [h, finrank_top, show Module.finrank ℝ Vel = 2 by simp [Vel]] at hd
      exact absurd hd (by decide)
    have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' ({e} : Set Dir)) ⊆ (L : Set Vel) := by
      rintro _ ⟨r, _, _, ⟨σ, hσ, rfl⟩, rfl⟩
      rw [show σ = e from hσ]
      exact L.smul_mem r (Submodule.subset_span (mem_singleton _))
    rw [scattering, smul_apply, smul_eq_mul,
      Measure.toSphere_apply' _ (measurableSet_singleton _),
      measure_mono_null hsub (Measure.addHaar_submodule volume L hL), mul_zero, mul_zero]

/-- Endpoint cosines occur only on the two null poles. -/
theorem scattering_cosine_interior (e : Dir) :
    ∀ᵐ σ ∂scattering, ⟪e.val, σ.val⟫ ∈ Ioo (-1 : ℝ) 1 := by
  let e' : Dir := ⟨-e.val, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, dir_norm]⟩
  filter_upwards [scattering.ae_ne e, scattering.ae_ne e'] with σ hσ hσ'
  have hsub : e.val - σ.val ≠ 0 :=
    sub_ne_zero.mpr (fun h => hσ (Subtype.ext h.symm))
  have hadd : e.val + σ.val ≠ 0 := by
    intro h
    exact hσ' (Subtype.ext (eq_neg_of_add_eq_zero_right h))
  have h₁ := pow_pos (norm_pos_iff.mpr hsub) 2
  have h₂ := pow_pos (norm_pos_iff.mpr hadd) 2
  simp only [norm_sub_sq_real, norm_add_sq_real, dir_norm] at h₁ h₂
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The circular average of a function of the cosine is independent
of the incoming direction. -/
theorem integral_change_axis (F : ℝ → ℝ) {u v : Vel} (h : ‖u‖ = ‖v‖) :
    (∫ σ, F ⟪u, σ.val⟫ ∂scattering) = ∫ σ, F ⟪v, σ.val⟫ ∂scattering := by
  obtain ⟨R, hR⟩ := exists_orthogonal_map h
  rw [← (rotateDir_preserving R).integral_comp (rotateDirEquiv R).measurableEmbedding
    (fun σ : Dir => F ⟪v, σ.val⟫)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change F ⟪u, σ.val⟫ = F ⟪v, R σ.val⟫
  rw [← hR, R.inner_map_map]

end BoltzmannSoft.Plane
