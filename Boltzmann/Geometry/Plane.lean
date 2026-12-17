module

public import Boltzmann.Collision.Polar

/-!
# Polar coordinates in the perpendicular plane

For `eq:large` (3.3), the velocity displacement at fixed partner lies in a
two-dimensional Euclidean plane. This module adapts the polar integration
proof in `Collision.Polar` to the plane. We use `eq_of_isotropic` to identify
the probability `circleLaw` with the azimuth about a nonzero axis, so that
the polar Jacobian takes the form 2πr.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Metric Submodule
open scoped ENNReal Real RealInnerProductSpace Pointwise

/-- Euclidean coordinates on a plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Normalised Lebesgue measure in the unit disk. -/
def diskLaw : Measure Plane :=
  (volume (ball (0 : Plane) 1))⁻¹ • volume.restrict (ball (0 : Plane) 1)

instance : IsProbabilityMeasure diskLaw where
  measure_univ := by
    rw [diskLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne

/-- The law of the unit direction of a point of the disk. -/
def circleLaw : Measure Plane := diskLaw.map NormedSpace.normalize

/-- Measurability of the radial projection. -/
theorem measurable_normalize : Measurable (NormedSpace.normalize : Plane → Plane) := by
  unfold NormedSpace.normalize
  fun_prop

instance : IsProbabilityMeasure circleLaw where
  measure_univ := by rw [circleLaw, Measure.map_apply measurable_normalize MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- Orthogonal transformations preserve the probability on the disk. -/
theorem preserve_diskLaw (T : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving T diskLaw diskLaw := by
  have heq : T ⁻¹' ball (0 : Plane) 1 = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, T.norm_map]
  have h := T.measurePreserving.restrict_preimage
    (measurableSet_ball (x := (0 : Plane)) (ε := (1 : ℝ)))
  rw [heq] at h
  exact h.smul_measure _

/-- Orthogonal transformations preserve the probability on the circle. -/
theorem preserve_circleLaw (T : Plane ≃ₗᵢ[ℝ] Plane) :
    MeasurePreserving T circleLaw circleLaw := by
  have heq : T ∘ NormedSpace.normalize = NormedSpace.normalize ∘ T := by
    funext x
    simp only [Function.comp_apply, NormedSpace.normalize, map_smul, T.norm_map]
  refine ⟨T.continuous.measurable, ?_⟩
  rw [circleLaw, Measure.map_map T.continuous.measurable measurable_normalize,
    heq, ← Measure.map_map measurable_normalize T.continuous.measurable,
    (preserve_diskLaw T).map_eq]

/-- Almost every direction has unit length. -/
theorem ae_circleLaw : ∀ᵐ x ∂circleLaw, ‖x‖ = 1 := by
  apply (ae_map_iff measurable_normalize.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  filter_upwards [show ∀ᵐ x : Plane, x ≠ 0 by simp [ae_iff]] with x hx
  exact NormedSpace.norm_normalize hx

/-- Length of the unit circle. -/
theorem circle_length :
    (volume : Measure Plane).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, show Module.finrank ℝ Plane = 2 by simp [Plane],
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1

/-- Tonelli in polar coordinates, with the radius as the outer variable. -/
theorem plane_lintegral_polar {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ ω, F (r.val • ω.val) ∂(volume : Measure Plane).toSphere
      ∂Measure.volumeIoiPow 1 := by
  have hp := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at hp
  let G := fun p : sphere (0 : Plane) 1 × Ioi (0 : ℝ) => F (p.2.val • p.1.val)
  have hm : Measurable G := hF.comp (by fun_prop)
  rw [← lintegral_prod_symm' G hm, ← hp.lintegral_comp hm]
  calc
    _ = ∫⁻ y : ({0}ᶜ : Set Plane), F y.val ∂((volume : Measure Plane).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = _ := by
      refine lintegral_congr (fun y => ?_)
      have h := congrArg Subtype.val ((homeomorphUnitSphereProd Plane).symm_apply_apply y)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h
      exact congrArg F h.symm

private theorem cone_eq (S : Set Plane) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' ((Subtype.val : sphere (0 : Plane) 1 → Plane) ⁻¹' S)) =
      (NormedSpace.normalize ⁻¹' S ∩ ball (0 : Plane) 1) \ {0} := by
  ext y
  constructor
  · intro h
    obtain ⟨r, hr, _, ⟨e, he, rfl⟩, rfl⟩ := Set.mem_smul.mp h
    have h₁ : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
    have h₂ : ‖r • e.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, h₁, mul_one]
    refine ⟨⟨?_, by rw [mem_ball, dist_zero_right, h₂]; exact hr.2⟩, ?_⟩
    · rw [mem_preimage, NormedSpace.normalize_smul_of_pos hr.1,
        NormedSpace.normalize_eq_self_of_norm_eq_one h₁]
      exact he
    · exact norm_ne_zero_iff.mp (h₂.trans_ne hr.1.ne')
  · rintro ⟨⟨hy, hb⟩, hn⟩
    have hne : y ≠ 0 := hn
    rw [mem_ball, dist_zero_right] at hb
    rw [mem_preimage] at hy
    let e : sphere (0 : Plane) 1 :=
      ⟨NormedSpace.normalize y, by rw [mem_sphere, dist_zero_right, NormedSpace.norm_normalize hne]⟩
    exact Set.mem_smul.mpr ⟨‖y‖, ⟨norm_pos_iff.mpr hne, hb⟩, e.val, ⟨e, hy, rfl⟩,
      NormedSpace.norm_smul_normalize y⟩

/-- The push-forward of surface measure is 2π times the uniform law
obtained from the ball. -/
theorem map_sphere_circleLaw :
    (volume : Measure Plane).toSphere.map Subtype.val = ENNReal.ofReal (2 * π) • circleLaw := by
  have hp := (measure_ball_pos volume (0 : Plane) (r := 1) zero_lt_one).ne'
  have hf : volume (ball (0 : Plane) 1) ≠ ∞ := measure_ball_lt_top.ne
  ext S hS
  rw [Measure.map_apply measurable_subtype_coe hS, Measure.toSphere_apply' _
    (measurable_subtype_coe hS), cone_eq, measure_sdiff_null (measure_singleton _),
    smul_apply, smul_eq_mul, circleLaw, Measure.map_apply measurable_normalize hS,
    diskLaw, smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_normalize hS),
    ← circle_length, Measure.toSphere_apply_univ, ← mul_assoc,
    mul_assoc _ (volume (ball (0 : Plane) 1)) _, ENNReal.mul_inv_cancel hp hf, mul_one]

/-- The polar formula with radius in ℝ, Jacobian r and a probability
average over the unit direction. -/
theorem lintegral_polar_plane {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v) = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 1) * ∫⁻ e, F (r • e) ∂circleLaw := by
  have hj (r : ℝ) :
      (∫⁻ e, F (r • e.val) ∂(volume : Measure Plane).toSphere) =
        ENNReal.ofReal (2 * π) * ∫⁻ e, F (r • e) ∂circleLaw := by
    have hm : Measurable (fun e : Plane => F (r • e)) := hF.comp (by fun_prop)
    rw [← lintegral_map hm measurable_subtype_coe, map_sphere_circleLaw,
      lintegral_smul_measure, smul_eq_mul]
  have hg : Measurable (fun r : ℝ => ∫⁻ e, F (r • e) ∂circleLaw) :=
    (hF.comp (show Measurable (fun p : ℝ × Plane => p.1 • p.2) by fun_prop)).lintegral_prod_right'
  rw [plane_lintegral_polar hF]
  simp_rw [hj]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun a : Ioi (0 : ℝ) => ∫⁻ e, F (a.val • e) ∂circleLaw)
        from hg.comp measurable_subtype_coe),
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

/-- An orthonormal identification of the perpendicular plane with ℝ². -/
def planeEquiv {e : Vel} (he : e ≠ 0) : Plane ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ := by
  letI : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton 2 he).repr.symm

/-- Embedding of the perpendicular plane into velocity space. -/
def planeMap {e : Vel} (he : e ≠ 0) : Plane →ₗᵢ[ℝ] Vel :=
  (ℝ ∙ e)ᗮ.subtypeₗᵢ.comp (planeEquiv he).toLinearIsometry

/-- The image of the plane map is orthogonal to the axis. -/
theorem planeMap_inner {e : Vel} (he : e ≠ 0) (x : Plane) :
    ⟪e, planeMap he x⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp (planeEquiv he x).property

/-- Every vector orthogonal to the axis is in the image. -/
theorem exists_planeMap_eq {e : Vel} (he : e ≠ 0) {x : Vel} (hx : ⟪e, x⟫ = 0) :
    ∃ u : Plane, planeMap he u = x := by
  obtain ⟨u, hu⟩ := (planeEquiv he).surjective
    ⟨x, mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
  exact ⟨u, congrArg Subtype.val hu⟩

/-- The projected affine velocity is no longer than the original vector. -/
theorem exists_plane_projection {e : Vel} (he : e ≠ 0) (x : Vel) :
    ∃ y : Plane, ∀ z : Plane, ‖y + z‖ ≤ ‖x + planeMap he z‖ := by
  let K := (ℝ ∙ e)ᗮ
  let y := (planeEquiv he).symm (K.orthogonalProjectionOnto x)
  refine ⟨y, fun z => ?_⟩
  have h := K.norm_orthogonalProjectionOnto_apply_le (x + planeMap he z)
  rw [map_add, show planeMap he z = ((planeEquiv he z : K) : Vel) by rfl,
    orthogonalProjectionOnto_mem_subspace_eq_self] at h
  rw [← (planeEquiv he).norm_map (y + z), map_add, show planeEquiv he y =
    K.orthogonalProjectionOnto x by exact (planeEquiv he).apply_symm_apply _]
  exact h

private theorem reflect_comm (T : Plane →ₗᵢ[ℝ] Vel) (u : Plane) :
    (ℝ ∙ T u)ᗮ.reflection ∘ T = T ∘ (ℝ ∙ u)ᗮ.reflection := by
  funext y
  simp only [Function.comp_apply, reflection_orthogonal_apply, reflection_singleton_apply,
    T.inner_map_map, T.norm_map, map_neg, map_sub, map_nsmul, map_smul]

/-- Uniform circle measure maps to the law of the perpendicular azimuth. -/
theorem map_circleLaw {e : Vel} (he : e ≠ 0) :
    MeasurePreserving (planeMap he) circleLaw (azimuth e) := by
  let T := planeMap he
  have hm := T.continuous.measurable
  have : IsProbabilityMeasure (circleLaw.map T) := by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  let S := {x : Vel | ‖x‖ = 1 ∧ ⟪e, x⟫ = 0}
  have hS : MeasurableSet S :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hT : ∀ᵐ x ∂circleLaw.map T, x ∈ S := by
    apply (ae_map_iff hm.aemeasurable hS).mpr
    filter_upwards [ae_circleLaw] with y hy
    exact ⟨(T.norm_map y).trans hy, planeMap_inner he y⟩
  refine ⟨hm, eq_of_isotropic hT (ae_azimuth e) ?_⟩
  intro x hx y hy
  let U := (ℝ ∙ (x - y))ᗮ.reflection
  obtain ⟨w, hw⟩ := exists_planeMap_eq he (show ⟪e, x - y⟫ = 0 by
    rw [inner_sub_right, hx.2, hy.2, sub_zero])
  have hfix : U e = e := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hx.2, hy.2, sub_zero]
  have hc : U ∘ T = T ∘ (ℝ ∙ w)ᗮ.reflection := by
    unfold U
    rw [← hw]
    exact reflect_comm T w
  refine ⟨U, U.isometry, reflection_sub (hx.1.trans hy.1.symm), ⟨U.continuous.measurable, ?_⟩, ?_⟩
  · rw [Measure.map_map U.continuous.measurable hm, hc, ← Measure.map_map hm
      (ℝ ∙ w)ᗮ.reflection.continuous.measurable, (preserve_circleLaw _).map_eq]
  · simpa only [hfix] using map_azimuth U e

/-- Polar coordinates for an integral over a perpendicular plane. -/
theorem lintegral_azimuth_plane {e : Vel} (he : e ≠ 0) {f : Vel → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : Plane, f (planeMap he z)) = ENNReal.ofReal (2 * π) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ ω, f (r • ω) ∂azimuth e := by
  rw [lintegral_polar_plane (F := fun z => f (planeMap he z)) (hf.comp (planeMap he).continuous.measurable)]
  congr 1
  refine lintegral_congr fun r => ?_
  rw [pow_one, ← (map_circleLaw he).lintegral_comp (f := fun ω => f (r • ω)) (hf.comp
    (show Measurable (fun ω : Vel => r • ω) by fun_prop))]
  simp only [map_smul]

end Boltzmann.Geometry
