module

public import Boltzmann.Collision.Frames
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Reflection identities for a sphere coordinate

To identify the angular convention in §1, `eq:boltz`, we first prove
that the coordinate of a uniform direction in three dimensions is
uniform on [−1,1]. The argument starts from reflection invariance
instead of taking a spherical-coordinate formula as a hypothesis.

Equation (1.1) (`eq:boltz`). See `Area.tilted_zero` and `Area.integrable_uniform`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Submodule Filter
open scoped RealInnerProductSpace

/-- The coordinate vectors for the velocity space. -/
def axis (i : Fin 3) : Vel := EuclideanSpace.single i 1

/-- Orthogonal coordinate functional. -/
theorem axis_coordinate (i : Fin 3) (z : Vel) : ⟪axis i, z⟫ = z i := by
  simp [axis, EuclideanSpace.inner_single_left]

/-- The coordinate axes form an orthonormal system. -/
theorem axis_inner (i j : Fin 3) : ⟪axis i, axis j⟫ = if i = j then 1 else 0 := by
  rw [axis_coordinate]
  simp [axis, PiLp.single_apply]

/-- Each coordinate axis has unit length. -/
theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  have h := axis_inner i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (axis i)])

/-- A sphere coordinate is bounded by one in absolute value. -/
theorem coordinate_le {z : Vel} (hz : ‖z‖ = 1) (i : Fin 3) : |z i| ≤ 1 :=
  (PiLp.norm_apply_le z i).trans_eq hz

/-- Every orthogonal map preserves the uniform law of a direction. -/
theorem preserves_uniform (T : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving T (azimuth 0) (azimuth 0) := by
  simpa only [map_zero] using map_azimuth T 0

/-- The real coordinate law depends only on the length of the axis. -/
theorem map_coordinate_eq {e u : Vel} (he : ‖e‖ = ‖u‖) :
    (azimuth 0).map (fun z => ⟪e, z⟫) = (azimuth 0).map (fun z => ⟪u, z⟫) := by
  let T := (ℝ ∙ (u - e))ᗮ.reflection
  have hu : T u = e := reflection_sub he.symm
  have h : (fun z => ⟪e, T z⟫) = fun z => ⟪u, z⟫ := by
    funext z
    rw [← hu, T.inner_map_map]
  conv_lhs => rw [← (preserves_uniform T).map_eq]
  rw [Measure.map_map (by fun_prop) T.continuous.measurable]
  exact congrArg (fun f => (azimuth 0).map f) h

/-- Reflecting the second axis leaves the first one fixed and negates
every mixed moment with one factor from the second axis. -/
theorem odd_zero {u y : Vel} (h : ⟪u, y⟫ = 0) (n : ℕ) :
    (∫ z, ⟪u, z⟫ ^ n * ⟪y, z⟫ ∂azimuth 0) = 0 := by
  let T := (ℝ ∙ y)ᗮ.reflection
  have hu : T u = u := reflection_mem_subspace_eq_self
    (mem_orthogonal_singleton_iff_inner_left.mpr h)
  have hy : T y = -y := reflection_orthogonalComplement_singleton_eq_neg y
  have h₁ (z : Vel) : ⟪u, T z⟫ = ⟪u, z⟫ := by
    simpa only [hu] using T.inner_map_map u z
  have h₂ (z : Vel) : ⟪y, T z⟫ = -⟪y, z⟫ := by
    have h' := T.inner_map_map y z
    rw [hy, inner_neg_left] at h'
    linarith only [h']
  have hi := (preserves_uniform T).integral_comp T.toHomeomorph.measurableEmbedding
    (fun z => ⟪u, z⟫ ^ n * ⟪y, z⟫)
  simp only [h₁, h₂, mul_neg, integral_neg] at hi
  linarith

/-- Reflection identity for a varying orthogonal pair. -/
theorem tilted_zero {i j : Fin 3} (h : i ≠ j) (n : ℕ) (r : ℝ) :
    (∫ z : Vel, (z i + r * z j) ^ n * (z j - r * z i) ∂azimuth 0) = 0 := by
  have h₀ : ⟪axis i + r • axis j, axis j - r • axis i⟫ = 0 := by
    simp [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      axis_inner, axis_norm, h, h.symm]
  simpa only [inner_add_left, inner_sub_left, real_inner_smul_left, axis_coordinate] using
    odd_zero h₀ n

/-- Integrability of any continuous sphere observable against its
normalised area measure. -/
theorem integrable_uniform {F : Vel → ℝ} (h : Continuous F) :
    Integrable F (azimuth 0) := by
  obtain ⟨C, hc⟩ := (isCompact_sphere (0 : Vel) 1).exists_bound_of_continuousOn h.continuousOn
  refine (integrable_const C).mono' h.aestronglyMeasurable ?_
  filter_upwards [ae_azimuth 0] with z hz
  exact hc z (by simpa [Metric.mem_sphere] using hz.1)

end Boltzmann.Area
