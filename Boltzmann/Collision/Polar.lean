module

public import Boltzmann.Collision.Frames
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar coordinates with a normalised direction in velocity space

In `eq:change` (2.1) and `eq:large` the partner direction has law `azimuth 0`.
The auxiliary polar formula and sphere area proof are adapted from
`boltzmann-singularities/lean`, focusing branch, Conservation/Polar.lean.
We identify the projected ball measure with the normalised surface
measure and use Lebesgue measure on the positive radii in
`lintegral_polar_vel`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Metric Set
open scoped ENNReal Real Pointwise

/-- Surface area of the velocity unit sphere. -/
theorem sphere_area :
    (volume : Measure Vel).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, show Module.finrank ℝ Vel = 3 by simp [Vel],
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

/-- Tonelli in polar coordinates, with the radius as the outer variable. -/
theorem velocity_lintegral_polar {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ r : Ioi (0 : ℝ),
      ∫⁻ ω, F (r.val • ω.val) ∂(volume : Measure Vel).toSphere
      ∂Measure.volumeIoiPow 2 := by
  have hp := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Vel - 1 = 2 by simp [Vel]] at hp
  let G := fun p : sphere (0 : Vel) 1 × Ioi (0 : ℝ) => F (p.2.val • p.1.val)
  have hm : Measurable G := hF.comp (by fun_prop)
  rw [← lintegral_prod_symm' G hm, ← hp.lintegral_comp hm]
  calc
    _ = ∫⁻ y : ({0}ᶜ : Set Vel), F y.val ∂((volume : Measure Vel).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = _ := by
      refine lintegral_congr (fun y => ?_)
      have h := congrArg Subtype.val ((homeomorphUnitSphereProd Vel).symm_apply_apply y)
      rw [homeomorphUnitSphereProd_symm_apply_coe] at h
      exact congrArg F h.symm

private theorem cone_eq (S : Set Vel) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' ((Subtype.val : sphere (0 : Vel) 1 → Vel) ⁻¹' S)) =
      (tangentDir 0 ⁻¹' S ∩ ball (0 : Vel) 1) \ {0} := by
  have ht (y : Vel) : tangentDir 0 y = NormedSpace.normalize y := by simp [tangentDir]
  ext y
  constructor
  · intro h
    obtain ⟨r, hr, _, ⟨e, he, rfl⟩, rfl⟩ := Set.mem_smul.mp h
    have h₁ : ‖e.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using e.property
    have h₂ : ‖r • e.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, h₁, mul_one]
    refine ⟨⟨?_, by rw [mem_ball, dist_zero_right, h₂]; exact hr.2⟩, ?_⟩
    · rw [mem_preimage, ht, NormedSpace.normalize_smul_of_pos hr.1,
        NormedSpace.normalize_eq_self_of_norm_eq_one h₁]
      exact he
    · exact norm_ne_zero_iff.mp (h₂.trans_ne hr.1.ne')
  · rintro ⟨⟨hy, hb⟩, hn⟩
    have hne : y ≠ 0 := hn
    rw [mem_ball, dist_zero_right] at hb
    rw [mem_preimage, ht] at hy
    let e : sphere (0 : Vel) 1 :=
      ⟨NormedSpace.normalize y, by rw [mem_sphere, dist_zero_right, NormedSpace.norm_normalize hne]⟩
    exact Set.mem_smul.mpr ⟨‖y‖, ⟨norm_pos_iff.mpr hne, hb⟩, e.val, ⟨e, hy, rfl⟩,
      NormedSpace.norm_smul_normalize y⟩

/-- The push-forward of surface measure is 4π times the uniform law
obtained from the ball. -/
theorem map_sphere_azimuth :
    (volume : Measure Vel).toSphere.map Subtype.val = ENNReal.ofReal (4 * π) • azimuth 0 := by
  have hp := (measure_ball_pos volume (0 : Vel) (r := 1) zero_lt_one).ne'
  have hf : volume (ball (0 : Vel) 1) ≠ ∞ := measure_ball_lt_top.ne
  ext S hS
  rw [Measure.map_apply measurable_subtype_coe hS, Measure.toSphere_apply' _
    (measurable_subtype_coe hS), cone_eq, measure_sdiff_null (measure_singleton _),
    smul_apply, smul_eq_mul, azimuth, Measure.map_apply (measurable_tangentDir_left _) hS,
    ballLaw, smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_tangentDir_left _ hS),
    ← sphere_area, Measure.toSphere_apply_univ, ← mul_assoc,
    mul_assoc _ (volume (ball (0 : Vel) 1)) _, ENNReal.mul_inv_cancel hp hf, mul_one]

/-- The polar formula with radius in ℝ, Jacobian r² and a probability
average over the unit direction. -/
theorem lintegral_polar_vel {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v) = ENNReal.ofReal (4 * π) * ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * ∫⁻ e, F (r • e) ∂azimuth 0 := by
  have hj (r : ℝ) :
      (∫⁻ e, F (r • e.val) ∂(volume : Measure Vel).toSphere) =
        ENNReal.ofReal (4 * π) * ∫⁻ e, F (r • e) ∂azimuth 0 := by
    have hm : Measurable (fun e : Vel => F (r • e)) := hF.comp (by fun_prop)
    rw [← lintegral_map hm measurable_subtype_coe, map_sphere_azimuth,
      lintegral_smul_measure, smul_eq_mul]
  have hg : Measurable (fun r : ℝ => ∫⁻ e, F (r • e) ∂azimuth 0) :=
    (hF.comp (show Measurable (fun p : ℝ × Vel => p.1 • p.2) by fun_prop)).lintegral_prod_right'
  rw [velocity_lintegral_polar hF]
  simp_rw [hj]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun a : Ioi (0 : ℝ) => ∫⁻ e, F (a.val • e) ∂azimuth 0)
        from hg.comp measurable_subtype_coe),
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

end Boltzmann
