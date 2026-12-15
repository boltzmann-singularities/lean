module

public import BoltzmannBlowup.Collision.Operator
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetry of the gain in the comparison argument

In §2.4 the two mixed terms of the gain in `eq:boltzmann` (1.1) combine
into twice one term. The antipodal map exchanges the outgoing velocities
and preserves the normalised angular measure. The main declarations are
`measurePreserving_scattering_neg` and `gain_comm`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace BoltzmannBlowup

private theorem cone_neg_preimage (s : Set (Metric.sphere (0 : Vel) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (Neg.neg ⁻¹' s)) =
      Neg.neg ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  rw [Set.mem_preimage]
  constructor
  · intro hx
    obtain ⟨r, hr, _, ⟨σ, hσ, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
    change -σ ∈ s at hσ
    refine Set.mem_smul.mpr ⟨r, hr, (-σ).val, ⟨-σ, hσ, rfl⟩, ?_⟩
    rw [coe_neg_sphere, smul_neg]
  · intro hx
    obtain ⟨r, hr, _, ⟨σ, hσ, rfl⟩, he⟩ := Set.mem_smul.mp hx
    refine Set.mem_smul.mpr ⟨r, hr, (-σ).val, ⟨-σ, ?_, rfl⟩, ?_⟩
    · change - -σ ∈ s
      rwa [neg_neg]
    · rw [coe_neg_sphere, smul_neg, he, neg_neg]

/-- The angular change of variables in §2.4 preserves the scattering measure.
The cone over the antipodal set is the negation of the original cone in ℝ³. -/
theorem measurePreserving_scattering_neg :
    MeasurePreserving Neg.neg scattering scattering := by
  have hm : Measurable (Neg.neg : Metric.sphere (0 : Vel) 1 → Metric.sphere (0 : Vel) 1) :=
    continuous_neg.measurable
  have hmap : (volume : Measure Vel).toSphere.map Neg.neg = (volume : Measure Vel).toSphere := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
      cone_neg_preimage, Measure.measure_preimage_neg]
  refine ⟨hm, ?_⟩
  rw [scattering, Measure.map_smul _ hm.aemeasurable, hmap]

/-- The gain in (1.1) is symmetric in its two inputs, as used for the
mixed terms of the positive part estimate in §2.4. -/
theorem gain_comm (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) :
    gain k f g t x v = gain k g f t x v := by
  have hp : MeasurePreserving (Prod.map (id : Vel → Vel) Neg.neg)
      collisionMeasure collisionMeasure :=
    (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg
  unfold gain
  refine (hp.integral_comp (MeasurableEmbedding.id.prodMap measurableEmbedding_neg)
    (gainTerm k (f t x) (g t x) v)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change gainTerm k (f t x) (g t x) v (z.1, -z.2) = _
  simp only [gainTerm, coe_neg_sphere, postV, postW, smul_neg, sub_eq_add_neg, neg_neg]
  rw [mul_comm (f t x _)]

end BoltzmannBlowup
