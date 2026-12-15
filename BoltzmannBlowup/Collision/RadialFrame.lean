module

public import BoltzmannBlowup.Collision.OriginFrame
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cylindrical coordinates for the collision measure

For the velocity-weight criterion in Remark 3 (`rem:schwartz`), we need
the angular law in (1.1), `eq:boltzmann`, with its precise normalisation.
Theorem `lintegral_axial` integrates first in the coordinate x along a
unit axis, with q the squared radius. This proof uses the area of planar
discs and applies to nonnegative measurable functions without a finiteness
assumption.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup

/-- The plane perpendicular to the chosen axis, in orthonormal coordinates. -/
private abbrev RadialPlane := EuclideanSpace ℝ (Fin 2)

private theorem radial_frame (e : Vel) (he : ‖e‖ = 1) :
    ∃ L : Vel ≃ᵐ ℝ × RadialPlane, MeasurePreserving L ∧
      ∀ w : Vel, (L w).1 = ⟪e, w⟫ ∧ ‖w‖ ^ 2 = (L w).1 ^ 2 + ‖(L w).2‖ ^ 2 := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let K : Submodule ℝ Vel := ℝ ∙ e
  let l : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton e he
  let _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  let p : ↥Kᗮ ≃ₗᵢ[ℝ] RadialPlane :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hn).repr
  let L : Vel ≃ᵐ ℝ × RadialPlane :=
    K.orthogonalDecomposition.toMeasurableEquiv.trans
      ((MeasurableEquiv.toLp 2 (K × Kᗮ)).symm.trans
        (MeasurableEquiv.prodCongr l.symm.toMeasurableEquiv p.toMeasurableEquiv))
  have hL : MeasurePreserving L :=
    K.orthogonalDecomposition.measurePreserving.trans
      ((WithLp.volume_preserving_ofLp K Kᗮ).trans
        (l.symm.measurePreserving.prod p.measurePreserving))
  refine ⟨L, hL, fun w => ?_⟩
  have h₁ : (L w).1 = ⟪e, w⟫ := by
    change l.symm (WithLp.ofLp (K.orthogonalDecomposition w)).1 = _
    rw [K.orthogonalDecomposition_apply]
    apply l.symm_apply_eq.mpr
    exact Subtype.ext (Submodule.starProjection_unit_singleton ℝ he w)
  have h₂ : ‖(L w).2‖ = ‖Kᗮ.starProjection w‖ := by
    change ‖p (WithLp.ofLp (K.orthogonalDecomposition w)).2‖ = _
    rw [p.norm_map, K.orthogonalDecomposition_apply]
    rfl
  refine ⟨h₁, ?_⟩
  have hp : K.starProjection w = ⟪e, w⟫ • e := Submodule.starProjection_unit_singleton ℝ he w
  rw [h₁, h₂, K.norm_sq_eq_add_norm_sq_starProjection w, hp, norm_smul,
    Real.norm_eq_abs, he, mul_one, sq_abs]

private theorem radial_plane_measure :
    MeasurePreserving (fun y : RadialPlane => ‖y‖ ^ 2) volume
      (ENNReal.ofReal π • (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := (volume : Measure RadialPlane).map (fun y => ‖y‖ ^ 2)
  let ν := ENNReal.ofReal π • (volume.restrict (Ioi (0 : ℝ)))
  have hm : Measurable (fun y : RadialPlane => ‖y‖ ^ 2) := by fun_prop
  have hν (a : ℝ) : ν (Iio a) = ENNReal.ofReal π * ENNReal.ofReal a := by
    unfold ν
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  have hfν (a : ℝ) : ν (Iio a) ≠ ∞ := by rw [hν]; finiteness
  have heq (a : ℝ) : μ (Iio a) = ν (Iio a) := by
    have hpre : (fun y : RadialPlane => ‖y‖ ^ 2) ⁻¹' Iio a = ball 0 (Real.sqrt a) := by
      ext y
      rw [mem_preimage, mem_Iio, mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg y)]
    unfold μ
    rw [Measure.map_apply hm measurableSet_Iio, hpre, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt', ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal a from bot_le), hν, mul_comm]
  have hfμ (a : ℝ) : μ (Iio a) ≠ ∞ := by rw [heq]; exact hfν a
  refine ⟨hm, Measure.ext_of_Ico' μ ν ?_ ?_⟩
  · intro a b hab
    rw [← Iio_sdiff_Iio]
    exact ((measure_mono sdiff_subset).trans_lt (hfμ b).lt_top).ne
  · intro a b hab
    rw [← Iio_sdiff_Iio, measure_sdiff (Iio_subset_Iio hab.le) nullMeasurableSet_Iio (hfμ a),
      measure_sdiff (Iio_subset_Iio hab.le) nullMeasurableSet_Iio (hfν a), heq, heq]

private theorem radial_plane_lintegral (x : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y : RadialPlane, G (x ^ 2 + ‖y‖ ^ 2)) =
      ENNReal.ofReal π * ∫⁻ q : ℝ, if x ^ 2 < q then G q else 0 := by
  have hm : Measurable (fun t => G (x ^ 2 + t)) := hG.comp (by fun_prop)
  rw [radial_plane_measure.lintegral_comp hm, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self
      (fun q => if x ^ 2 < q then G q else 0) (x ^ 2)]
  congr 1
  exact lintegral_congr fun t => by simp [Set.indicator]

/-- The axial coordinate x and the squared radius q have joint density π
on the region x² < q, for any unit axis e. -/
theorem lintegral_axial {e : Vel} (he : ‖e‖ = 1)
    {G : ℝ → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry G)) :
    (∫⁻ w : Vel, G ⟪e, w⟫ (‖w‖ ^ 2)) = ENNReal.ofReal π *
      ∫⁻ q : ℝ, ∫⁻ x in Ioo (-Real.sqrt q) (Real.sqrt q), G x q := by
  obtain ⟨L, hL, h⟩ := radial_frame e he
  let F := fun p : ℝ × RadialPlane => G p.1 (p.1 ^ 2 + ‖p.2‖ ^ 2)
  have hF : Measurable F :=
    hm.comp (show Measurable (fun p : ℝ × RadialPlane => (p.1, p.1 ^ 2 + ‖p.2‖ ^ 2))
      by fun_prop)
  let K := fun x q : ℝ => if x ^ 2 < q then G x q else 0
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt (measurable_fst.pow_const 2) measurable_snd)
      hm measurable_const
  have h₁ : (∫⁻ w : Vel, G ⟪e, w⟫ (‖w‖ ^ 2)) = ∫⁻ p, F p ∂volume.prod volume := by
    refine Eq.trans ?_ (hL.lintegral_comp hF)
    refine lintegral_congr fun w => ?_
    rw [← (h w).1, (h w).2]
  have h₂ (x : ℝ) : (∫⁻ y, F (x,y)) = ENNReal.ofReal π * ∫⁻ q, K x q :=
    radial_plane_lintegral x (G := G x) (hm.comp
      (show Measurable (fun q : ℝ => (x, q)) by fun_prop))
  rw [h₁, lintegral_prod _ hF.aemeasurable]
  simp_rw [h₂]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hK.aemeasurable]
  congr 1
  refine lintegral_congr fun q => ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x => ?_
  have hs : x ∈ Ioo (-Real.sqrt q) (Real.sqrt q) ↔ x ^ 2 < q := by
    rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg _), sq_abs]
  simp only [K, Set.indicator, hs]

end BoltzmannBlowup
