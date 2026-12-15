module

public import BoltzmannBlowup.Fluid.Classical.Pair

/-!
# Similarity covariance of the collision operator

The commuting fields in §5 (`eq:control`) arise by simultaneous
orthogonal transformations, dilations with the Jacobian factor, and
velocity translations. These identities are valid for each pair integral
using the actual normalised sphere measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

open scoped Pointwise

variable (O : Vel ≃ₗᵢ[ℝ] Vel)

/-- Angular transformation associated with an orthogonal map. -/
def turn (σ : Metric.sphere (0 : Vel) 1) : Metric.sphere (0 : Vel) 1 :=
  ⟨O σ.val, by simpa only [Metric.mem_sphere, dist_zero_right, O.norm_map] using σ.prop⟩

private theorem turn_embedding : MeasurableEmbedding (turn O) :=
  (show Isometry (turn O) from fun a b => O.isometry a.val b.val).isClosedEmbedding.measurableEmbedding

private theorem cone_preimage (s : Set (Metric.sphere (0 : Vel) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (turn O ⁻¹' s)) =
      O ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  rw [Set.mem_preimage]
  constructor
  · intro hx
    obtain ⟨r, hr, _, ⟨σ, hσ, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
    exact Set.mem_smul.mpr ⟨r, hr, (turn O σ).val, ⟨turn O σ, hσ, rfl⟩, (map_smul O r σ.val).symm⟩
  · intro hx
    obtain ⟨r, hr, _, ⟨σ, hσ, rfl⟩, he⟩ := Set.mem_smul.mp hx
    refine Set.mem_smul.mpr ⟨r, hr, (turn O.symm σ).val, ⟨turn O.symm σ, ?_, rfl⟩, ?_⟩
    · have h : turn O (turn O.symm σ) = σ := Subtype.ext (O.apply_symm_apply _)
      rwa [Set.mem_preimage, h]
    · change r • O.symm σ.val = x
      rw [← map_smul, he, O.symm_apply_apply]

/-- Invariance of the scattering probability measure under orthogonal transformations. -/
theorem turn_preserving : MeasurePreserving (turn O) scattering scattering := by
  have hm := (turn_embedding O).measurable
  have hmap : (volume : Measure Vel).toSphere.map (turn O) = (volume : Measure Vel).toSphere := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
      cone_preimage, O.measurePreserving.measure_preimage_emb O.toHomeomorph.measurableEmbedding]
  refine ⟨hm, ?_⟩
  rw [scattering, Measure.map_smul _ hm.aemeasurable, hmap]

private theorem turn_integral (g : CollisionSpace → ℝ) :
    (∫ p : CollisionSpace, g (O p.1, turn O p.2) ∂collisionMeasure) =
      ∫ p, g p ∂collisionMeasure :=
  (O.measurePreserving.prod (turn_preserving O)).integral_comp
    (O.toHomeomorph.measurableEmbedding.prodMap (turn_embedding O)) g

private theorem scale_integral {r : ℝ} (hr : 0 < r) (g : CollisionSpace → ℝ) :
    (∫ p : CollisionSpace, g (r • p.1, p.2) ∂collisionMeasure) =
      (r ^ 3)⁻¹ * ∫ p, g p ∂collisionMeasure := by
  have h : MeasurableEmbedding (fun w : Vel => r • w) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).measurableEmbedding
  have e : MeasurableEmbedding (Prod.map (fun w : Vel => r • w)
      (id : Metric.sphere (0 : Vel) 1 → _)) := h.prodMap MeasurableEmbedding.id
  change (∫ p, g (Prod.map (fun w : Vel => r • w) id p) ∂volume.prod scattering) = _
  rw [← e.integral_map, ← Measure.map_prod_map _ _ h.measurable measurable_id, Measure.map_id,
    Measure.map_addHaar_smul _ hr.ne', Measure.prod_smul_left, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), smul_eq_mul]
  simp only [show Module.finrank ℝ Vel = 3 by simp [Vel]]
  rfl

private theorem translate_integral (b : Vel) (g : CollisionSpace → ℝ) :
    (∫ p : CollisionSpace, g (p.1 + b, p.2) ∂collisionMeasure) =
      ∫ p, g p ∂collisionMeasure :=
  ((measurePreserving_add_right volume b).prod (MeasurePreserving.id scattering)).integral_comp
    ((MeasurableEquiv.addRight b).measurableEmbedding.prodMap MeasurableEmbedding.id) g

private theorem similarity_integral {r : ℝ} (hr : 0 < r) (b : Vel) (g : CollisionSpace → ℝ) :
    (∫ p : CollisionSpace, g (r • O p.1 + b, turn O p.2) ∂collisionMeasure) =
      (r ^ 3)⁻¹ * ∫ p, g p ∂collisionMeasure := by
  refine (turn_integral O (fun p => g (r • p.1 + b, p.2))).trans ?_
  exact (scale_integral hr (fun p => g (p.1 + b, p.2))).trans
    (congrArg ((r ^ 3)⁻¹ * ·) (translate_integral b g))

private theorem term_similarity (d : Bool) {r : ℝ} (hr : 0 < r) (b : Vel)
    (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    term d (fun w => f (r • O w + b)) v p =
      term d f (r • O v + b) (r • O p.1 + b, turn O p.2) := by
  have he : ‖r • O v + b - (r • O p.1 + b)‖ = r * ‖v - p.1‖ := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg hr.le, O.norm_map]
  cases d
  · rfl
  · simp only [term, first, second, ite_true, postV, postW, he, turn, map_smul, map_add, map_sub]
    congr 2 <;> module

/-- The cubic Jacobian makes the product of transformed inputs commute
exactly with the pair integral. -/
theorem pair_similarity (d : Bool) {r : ℝ} (hr : 0 < r) (b : Vel)
    (f : Vel → ℝ) (v : Vel) :
    r ^ 3 * pair d f (r • O v + b) = pair d (fun w => r ^ 3 * f (r • O w + b)) v := by
  have he (p : CollisionSpace) : term d (fun w => r ^ 3 * f (r • O w + b)) v p =
      (r ^ 3 * r ^ 3) * term d f (r • O v + b) (r • O p.1 + b, turn O p.2) := by
    rw [← term_similarity O d hr b f v p]
    unfold term
    ring
  simp only [pair, he]
  rw [integral_const_mul, similarity_integral O hr b (term d f (r • O v + b))]
  field_simp

end BoltzmannBlowup.Fluid.Classical
