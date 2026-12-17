module

public import Boltzmann.Angular.Area.Latitude

/-!
# Coordinates with respect to the incoming axis

Section 1, `eq:boltz`. A direction decomposes into the cosine of the
scattering angle and the direction of the transverse projection. The
latter is well defined almost everywhere under the spherical law.

Equation (1.1) (`eq:boltz`). See `Area.ae_transverse` and `Area.inner_direction`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

/-- Cosine and transverse direction. -/
def coordinates (e z : Vel) : ℝ × Vel := (⟪e, z⟫, tangentDir e z)

/-- Reassemble a direction from the cosine and the azimuth. -/
def direction (e : Vel) (p : ℝ × Vel) : Vel :=
  p.1 • e + Real.sqrt (1 - p.1 ^ 2) • p.2

/-- Joint measurability of the coordinates in the sphere variable. -/
theorem measurable_coordinates (e : Vel) : Measurable (coordinates e) :=
  (continuous_const.inner continuous_id).measurable.prodMk (measurable_tangentDir_left e)

/-- Joint measurability of the inverse angular chart. -/
theorem measurable_direction (e : Vel) : Measurable (direction e) := by
  unfold direction
  fun_prop

variable {e z : Vel}

/-- Pythagoras gives the transverse length. -/
theorem transverse_sq (he : ‖e‖ = 1) (hz : ‖z‖ = 1) :
    ‖z - ⟪e, z⟫ • e‖ ^ 2 = 1 - ⟪e, z⟫ ^ 2 := by
  rw [norm_sub_sq_real, hz, real_inner_smul_right, real_inner_comm e z, norm_smul,
    Real.norm_eq_abs, he, mul_one, sq_abs]
  ring

/-- Reconstruction, valid even at the two poles. -/
theorem direction_coordinates (he : ‖e‖ = 1) (hz : ‖z‖ = 1) :
    direction e (coordinates e z) = z := by
  simp only [direction, coordinates, tangentDir, he, one_pow, div_one]
  rw [← transverse_sq he hz, Real.sqrt_sq (norm_nonneg _), NormedSpace.norm_smul_normalize,
    add_sub_cancel]

/-- Outside the poles the transverse projection is nonzero. -/
theorem norm_tangentDir (he : ‖e‖ = 1) (hz : ‖z‖ = 1)
    (h : ⟪e, z⟫ ∈ Ioo (-1 : ℝ) 1) :
    ‖tangentDir e z‖ = 1 := by
  rw [tangentDir, he, one_pow, div_one]
  apply NormedSpace.norm_normalize
  intro hzero
  have hs := transverse_sq he hz
  rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hs
  nlinarith only [h.1, h.2, hs]

/-- The uniform sphere law has zero mass at the two poles. -/
theorem ae_transverse (he : ‖e‖ = 1) : ∀ᵐ z ∂azimuth 0, ‖tangentDir e z‖ = 1 := by
  have ht : ∀ᵐ z ∂azimuth 0, ⟪e, z⟫ ∈ Ioo (-1 : ℝ) 1 := by
    have hm : Measurable (fun z => ⟪e, z⟫) := (continuous_const.inner continuous_id).measurable
    apply (ae_map_iff hm.aemeasurable (p := fun r => r ∈ Ioo (-1 : ℝ) 1)
      measurableSet_Ioo).mp
    rw [map_latitude he]
    exact ae_latitude_open
  filter_upwards [ae_azimuth 0, ht] with z hz h
  exact norm_tangentDir he hz.1 h

/-- For a fixed orthogonal direction the reconstructed cosine is exact. -/
theorem inner_direction (he : ‖e‖ = 1) (hz : ⟪e, z⟫ = 0) (t : ℝ) :
    ⟪e, direction e (t,z)⟫ = t := by
  simp only [direction, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, hz, one_pow, mul_one, mul_zero, add_zero]

end Boltzmann.Area
