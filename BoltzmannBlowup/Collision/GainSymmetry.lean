module

public import BoltzmannBlowup.Collision.Measure
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Antipodal symmetry of the angular measure

Reversing the relative direction exchanges the two outgoing velocities
in `eq:BE`. The normalised angular measure is invariant under this map.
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

/-- The antipodal map preserves the scattering measure.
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

end BoltzmannBlowup
