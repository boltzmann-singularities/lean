module

public import BoltzmannBlowup.Fluid.Gain.Scale
public import BoltzmannBlowup.Collision.RadialFrame
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Orthogonal frames for the collision planes

Section 4, derivation of `eq:plane` (4.3). For each fixed normal the
collision plane is an isometric copy of the Euclidean plane. We do not
need to select frames measurably in the normal. The declarations
`frame_nonempty` and `plane_localisation` give the volume law and the
estimate after projection of a centre.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Submodule
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Gain

/-- Euclidean coordinates on a collision plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A choice of orthonormal coordinates with a distinguished first axis.
The plane carries the Euclidean area measure in the remaining coordinates. -/
structure PlaneFrame (e : Vel) where
  /-- The normal has unit length. -/
  unit : ‖e‖ = 1
  /-- The embedding of the transverse plane. -/
  embed : Plane →ₗᵢ[ℝ] Vel
  /-- The plane is perpendicular to the axis. -/
  orthogonal : ∀ b, ⟪e, embed b⟫ = 0
  /-- Every point has coordinates in this frame. -/
  complete : ∀ x : Vel, ∃ t : ℝ, ∃ b, x = t • e + embed b
  /-- Cartesian volume in this frame is the product of length and area. -/
  volume_law : MeasurePreserving (fun p : ℝ × Plane => p.1 • e + embed p.2)
    (volume.prod volume) volume

/-- An orthonormal frame can be chosen with any prescribed unit normal. -/
theorem frame_nonempty {e : Vel} (he : ‖e‖ = 1) : Nonempty (PlaneFrame e) := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let K : Submodule ℝ Vel := ℝ ∙ e
  let l : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton e he
  let _ : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp [Vel]⟩
  let p : ↥Kᗮ ≃ₗᵢ[ℝ] Plane :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hn).repr
  let E : Plane →ₗᵢ[ℝ] Vel := Kᗮ.subtypeₗᵢ.comp p.symm.toLinearIsometry
  let L : Vel ≃ᵐ ℝ × Plane :=
    K.orthogonalDecomposition.toMeasurableEquiv.trans
      ((MeasurableEquiv.toLp 2 (K × Kᗮ)).symm.trans
        (MeasurableEquiv.prodCongr l.symm.toMeasurableEquiv p.toMeasurableEquiv))
  have hL : MeasurePreserving L :=
    K.orthogonalDecomposition.measurePreserving.trans
      ((WithLp.volume_preserving_ofLp K Kᗮ).trans
        (l.symm.measurePreserving.prod p.measurePreserving))
  have hs : (⇑L.symm) = (fun q : ℝ × Plane => q.1 • e + E q.2) := by
    funext q
    change K.orthogonalDecomposition.symm (WithLp.toLp 2 (l q.1, p.symm q.2)) = _
    rw [K.orthogonalDecomposition_symm_apply]
    rfl
  refine ⟨⟨he, E, ?_, ?_, ?_⟩⟩
  · intro b
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.symm b).property
  · intro x
    refine ⟨(L x).1, (L x).2, ?_⟩
    exact (L.symm_apply_apply x).symm.trans (congrFun hs (L x))
  · rw [← hs]
    exact hL.symm L

namespace PlaneFrame

variable {e : Vel} (P : PlaneFrame e)

/-- The first coordinate is the projection on the prescribed axis. -/
theorem axial (t : ℝ) (b : Plane) : ⟪e, t • e + P.embed b⟫ = t := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    P.unit, P.orthogonal]
  ring

/-- Pythagoras in the collision frame. -/
theorem norm_sq (t : ℝ) (b : Plane) : ‖t • e + P.embed b‖ ^ 2 = t ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, P.orthogonal, norm_smul, P.unit,
    Real.norm_eq_abs, mul_one, sq_abs, P.embed.norm_map]
  ring

/-- Projecting the centre of the spatial factor can only decrease the distance. -/
theorem projection (x : Vel) :
    ∃ c : Plane, ∀ (b : Plane) (r : ℝ), ‖c + r • b‖ ≤ ‖x + r • P.embed b‖ := by
  obtain ⟨t, c, rfl⟩ := P.complete x
  refine ⟨c, fun b r => ?_⟩
  rw [add_assoc, ← P.embed.map_smul, ← map_add]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [P.norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Tonelli in rectangular coordinates with the chosen normal. -/
theorem lintegral {F : Vel → ℝ≥0∞} (hm : Measurable F) :
    (∫⁻ w, F w) = ∫⁻ t : ℝ, ∫⁻ b : Plane, F (t • e + P.embed b) := by
  rw [← P.volume_law.lintegral_comp hm, lintegral_prod (fun q : ℝ × Plane => F (q.1 • e + P.embed q.2))
    (hm.comp P.volume_law.measurable).aemeasurable]

end PlaneFrame

/-- Integrating a translated spatial weight on an arbitrary plane costs
at most the inverse squared scale. The constant is independent of the
frame and of the centre, including its distance from the plane. -/
theorem plane_localisation :
    ∃ C : ℝ, 0 < C ∧ ∀ {e : Vel} (P : PlaneFrame e) (x : Vel) (r : ℝ), r ≠ 0 →
      IntegralBound volume (fun b => bracket (x + r • P.embed b) ^ (-(7 : ℝ)))
        (|r|⁻¹ ^ 2 * C) := by
  let f : Plane → ℝ := fun b => (1 + ‖b‖ ^ 2) ^ (-(7 : ℝ) / 2)
  have hi : Integrable f := integrable_rpow_neg_one_add_norm_sq (by simp [Plane]; norm_num)
  have hn (b : Plane) : 0 ≤ f b := by unfold f; positivity
  have h := IntegralBound.of_nonneg hn hi
    (show (∫ b, f b) ≤ 1 + ∫ b, f b from le_add_of_nonneg_left zero_le_one)
  refine ⟨1 + ∫ b, f b, add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hn), ?_⟩
  intro e P x r hr
  obtain ⟨c, hc⟩ := P.projection x
  have ha := h.affine c hr
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane]] at ha
  refine ha.mono fun b => ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)]
  unfold f bracket
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hc b r) 2) _))
    (by norm_num)

end BoltzmannBlowup.Fluid.Gain
