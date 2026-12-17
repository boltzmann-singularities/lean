module

public import BoltzmannSoft.Plane.Angular.Polar
public import BoltzmannSoft.Angular.Sphere

/-!
# Rotating the collision axes

Remark 4 on dimension two. Section 2.1, `eq:shell` (2.2). Orthogonal invariance
follows from the cone definition of surface area. Theorem `rotateDir_preserving`
handles the normalised scattering measure and `angularWeight_rotate` handles the
conditional density.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace BoltzmannSoft.Plane

/-- The action of an orthogonal transformation on the unit sphere. -/
abbrev rotateDir (R : Vel ≃ₗᵢ[ℝ] Vel) : Dir → Dir := Isotropy.rotateDir R

/-- Measurability of the induced action on the unit sphere. -/
theorem measurable_rotateDir (R : Vel ≃ₗᵢ[ℝ] Vel) : Measurable (rotateDir R) :=
  Isotropy.measurable_rotateDir R

/-- The rotation of directions as a measurable isomorphism. -/
abbrev rotateDirEquiv (R : Vel ≃ₗᵢ[ℝ] Vel) : Dir ≃ᵐ Dir := Isotropy.rotateDirEquiv R

/-- Orthogonal isometries preserve the surface measure used for scattering. -/
theorem rotateDir_preserving (R : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving (rotateDir R) scattering scattering :=
  Isotropy.rotateDir_preserving (ENNReal.ofReal (2 * Real.pi))⁻¹ R

/-- The relative cosine is invariant under simultaneous rotation. -/
theorem angularWeight_rotate (k : Kernel) (R : Vel ≃ₗᵢ[ℝ] Vel) (u : Vel) (σ : Dir) :
    angularWeight k (R u) (rotateDir R σ) = angularWeight k u σ := by
  change k.b ⟪‖R u‖⁻¹ • R u, R σ.val⟫ = k.b ⟪‖u‖⁻¹ • u, σ.val⟫
  rw [R.norm_map, ← map_smul, R.inner_map_map]

/-- Equal lengths suffice to exchange two vectors by an orthogonal map. -/
theorem exists_orthogonal_map {x y : Vel} (h : ‖x‖ = ‖y‖) :
    ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R x = y :=
  Isotropy.exists_orthogonal_map h

end BoltzmannSoft.Plane
