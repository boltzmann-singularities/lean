module

public import BoltzmannSoft.Angular.Euclidean
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Rotating the collision axes

Section 2.1, `eq:shell` (2.2). Theorem `rotateDir_preserving` proves orthogonal
invariance of surface measure from its cone definition, in every dimension.
Reflection in the hyperplane normal to the difference of two equal-length vectors
gives `exists_orthogonal_map`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace BoltzmannSoft.Isotropy

variable {n : ℕ}
local notation "E" => Space n
local notation "U" => Direction n

/-- The action of an orthogonal transformation on the unit sphere. -/
def rotateDir (R : E ≃ₗᵢ[ℝ] E) (e : U) : U :=
  ⟨R e.val, by simpa only [mem_sphere, dist_zero_right, R.norm_map] using e.property⟩

/-- Measurability of the induced action on the unit sphere. -/
theorem measurable_rotateDir (R : E ≃ₗᵢ[ℝ] E) : Measurable (rotateDir R) :=
  (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk

/-- The rotation of directions as a measurable isomorphism. -/
def rotateDirEquiv (R : E ≃ₗᵢ[ℝ] E) : U ≃ᵐ U where
  toFun := rotateDir R
  invFun := rotateDir R.symm
  left_inv e := Subtype.ext (R.symm_apply_apply e.val)
  right_inv e := Subtype.ext (R.apply_symm_apply e.val)
  measurable_toFun := measurable_rotateDir R
  measurable_invFun := measurable_rotateDir R.symm

/-- Orthogonal isometries preserve the surface measure used for scattering. -/
theorem rotateDir_preserving (c : ℝ≥0∞) (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (rotateDir R) (c • (volume : Measure E).toSphere)
      (c • (volume : Measure E).toSphere) := by
  have hm := measurable_rotateDir R
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have he : Ioo (0 : ℝ) 1 • (Subtype.val '' (rotateDir R ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨r, hr, R e.val, ⟨rotateDir R e, he, rfl⟩, (map_smul R r e.val).symm⟩
    · rintro ⟨r, hr, _, ⟨e, he, rfl⟩, hx⟩
      have hin : rotateDir R (rotateDir R.symm e) ∈ s := by
        rw [show rotateDir R (rotateDir R.symm e) = e from Subtype.ext (R.apply_symm_apply e.val)]
        exact he
      refine ⟨r, hr, R.symm e.val, ⟨rotateDir R.symm e, hin, rfl⟩, R.injective ?_⟩
      rw [map_smul, R.apply_symm_apply]
      exact hx
  rw [Measure.map_apply hm hs, smul_apply, smul_apply,
    Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs, he,
    R.measurePreserving.measure_preimage_emb R.toMeasurableEquiv.measurableEmbedding]

/-- Equal lengths suffice to exchange two vectors by an orthogonal map. -/
theorem exists_orthogonal_map {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R x = y :=
  ⟨_, Submodule.reflection_sub h⟩

end BoltzmannSoft.Isotropy
