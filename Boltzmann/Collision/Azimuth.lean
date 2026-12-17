module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The azimuthal probability measure

In §2 (`eq:change` (2.1)) the direction ω is uniform on the circle perpendicular
to the relative velocity. We sample the unit ball with normalised volume,
project onto the perpendicular plane and normalise. This avoids a choice
of frame depending on the velocity. The discarded axis has zero volume.

`ae_azimuth` gives the support, `map_azimuth` proves orthogonal covariance,
and `integral_azimuth_id` gives the cancellation of the linear term in
`eq:slow` and `eq:small`. At zero relative velocity the same prescription
produces the uniform law on the sphere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal

namespace Boltzmann

/-- Uniform probability measure on the open unit ball in velocity space. -/
def ballLaw : Measure Vel :=
  (volume (ball (0 : Vel) 1))⁻¹ • volume.restrict (ball (0 : Vel) 1)

instance : IsProbabilityMeasure ballLaw where
  measure_univ := by
    rw [ballLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne

/-- Orthogonal transformations preserve the normalised ball law. -/
theorem preserve_ballLaw (T : Vel ≃ₗᵢ[ℝ] Vel) : MeasurePreserving T ballLaw ballLaw := by
  have heq : T ⁻¹' ball (0 : Vel) 1 = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, T.norm_map]
  have h := T.measurePreserving.restrict_preimage
    (measurableSet_ball (x := (0 : Vel)) (ε := (1 : ℝ)))
  rw [heq] at h
  exact h.smul_measure _

/-- The normalised projection of a point onto the plane normal to e. -/
def tangentDir (e y : Vel) : Vel :=
  NormedSpace.normalize (y - (⟪e, y⟫ / ‖e‖ ^ 2) • e)

/-- The direction may be integrated jointly in the axis and the ball sample. -/
theorem measurable_tangentDir : Measurable (Function.uncurry tangentDir) := by
  have h : Measurable (fun p : Vel × Vel => ⟪p.1, p.2⟫) :=
    (continuous_fst.inner continuous_snd).measurable
  unfold Function.uncurry tangentDir NormedSpace.normalize
  fun_prop

/-- Measurability for a fixed axis. -/
theorem measurable_tangentDir_left (e : Vel) : Measurable (tangentDir e) :=
  by
    have h : Measurable (fun y : Vel => ⟪e, y⟫) :=
      (continuous_const.inner continuous_id).measurable
    unfold tangentDir NormedSpace.normalize
    fun_prop

/-- Uniform azimuthal law about the axis e. -/
def azimuth (e : Vel) : Measure Vel := ballLaw.map (tangentDir e)

instance (e : Vel) : IsProbabilityMeasure (azimuth e) := by
  unfold azimuth
  infer_instance

/-- The exceptional axis is negligible, including for the zero axis. -/
theorem ae_ballLaw_off_axis (e : Vel) : ∀ᵐ y ∂ballLaw, y ∉ ℝ ∙ e := by
  have hne : (ℝ ∙ e : Submodule ℝ Vel) ≠ ⊤ := by
    by_cases he : e = 0
    · simp [he]
    · have h := finrank_span_singleton (K := ℝ) he
      intro htop
      rw [htop] at h
      simp [Vel] at h
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  simp only [ae_iff, not_not]
  exact Measure.addHaar_submodule volume _ hne

/-- Projection removes the axial component. -/
theorem tangentDir_inner (e y : Vel) : ⟪e, tangentDir e y⟫ = 0 := by
  by_cases he : e = 0
  · simp [he]
  rw [tangentDir, NormedSpace.normalize, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he)), sub_self, mul_zero]

/-- The sampled azimuth has unit length and is perpendicular to e. -/
theorem ae_azimuth (e : Vel) : ∀ᵐ ω ∂azimuth e, ‖ω‖ = 1 ∧ ⟪e, ω⟫ = 0 := by
  apply (ae_map_iff (measurable_tangentDir_left e).aemeasurable
    ((isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet)).mpr
  filter_upwards [ae_ballLaw_off_axis e] with y hy
  refine ⟨NormedSpace.norm_normalize ?_, tangentDir_inner e y⟩
  exact fun h => hy (Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp h).symm⟩)

/-- Common orthogonal transformations commute with sampling. -/
theorem tangentDir_map (T : Vel ≃ₗᵢ[ℝ] Vel) (e y : Vel) :
    tangentDir (T e) (T y) = T (tangentDir e y) := by
  rw [tangentDir, tangentDir, T.inner_map_map, T.norm_map, ← map_smul, ← map_sub,
    NormedSpace.normalize, NormedSpace.normalize, T.norm_map, map_smul]

/-- The azimuthal average transforms covariantly, in particular it is
rotation invariant under all rotations fixing its axis. -/
theorem map_azimuth (T : Vel ≃ₗᵢ[ℝ] Vel) (e : Vel) :
    MeasurePreserving T (azimuth e) (azimuth (T e)) := by
  refine ⟨T.continuous.measurable, ?_⟩
  have heq : T ∘ tangentDir e = tangentDir (T e) ∘ T :=
    funext fun y => (tangentDir_map T e y).symm
  rw [azimuth, azimuth, Measure.map_map T.continuous.measurable (measurable_tangentDir_left e),
    heq, ← Measure.map_map (measurable_tangentDir_left (T e)) T.continuous.measurable,
    (preserve_ballLaw T).map_eq]

/-- The direction of the axis is immaterial. -/
theorem azimuth_neg (e : Vel) : azimuth (-e) = azimuth e := by
  have heq : tangentDir (-e) = tangentDir e := by
    funext y
    simp [tangentDir, neg_div]
  rw [azimuth, azimuth, heq]

/-- Scaling the axis by a nonzero scalar gives the same circle law. -/
theorem azimuth_smul {a : ℝ} (ha : a ≠ 0) (e : Vel) : azimuth (a • e) = azimuth e := by
  have heq : tangentDir (a • e) = tangentDir e := by
    funext y
    by_cases he : e = 0
    · simp [he]
    unfold tangentDir
    rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
    have hn := norm_ne_zero_iff.mpr he
    congr 3
    field_simp
  rw [azimuth, azimuth, heq]

/-- Symmetry under the antipodal map. -/
theorem preserve_azimuth_neg (e : Vel) : MeasurePreserving Neg.neg (azimuth e) (azimuth e) := by
  have h := map_azimuth (LinearIsometryEquiv.neg ℝ) e
  change MeasurePreserving Neg.neg (azimuth e) (azimuth (-e)) at h
  rwa [azimuth_neg] at h

/-- First moment cancellation needed in the non-cutoff case. -/
theorem integral_azimuth_id (e : Vel) : (∫ ω, ω ∂azimuth e) = 0 := by
  have h := (preserve_azimuth_neg e).integral_comp
    (MeasurableEquiv.neg Vel).measurableEmbedding (fun ω => ω)
  rw [integral_neg] at h
  have hz : (2 : ℝ) • (∫ ω, ω ∂azimuth e) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end Boltzmann
