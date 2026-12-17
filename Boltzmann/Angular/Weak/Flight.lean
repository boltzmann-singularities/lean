module

public import Boltzmann.Geometry.Pair
public import Boltzmann.Data.Weak

/-!
# Pair integration on the open slab

Section 5, just before conservation. The spatial line estimate in
`Geometry.integrable_pairCost` gains one inverse relative speed. We
group time with position and the two incoming velocities with each
other so that the resulting integrable bound applies to the velocity
slices and to spacetime integration.

Section 5 (`sec:limit`). See `Symmetric.integrable_cost` and `Symmetric.integral_slab`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Geometry Filter

/-- A time and a position in the open time slab. -/
abbrev Base := ℝ × Vel

/-- The product measure on time and position. -/
def baseMeasure : Measure Base := (volume.restrict (Ioo (0 : ℝ) 2)).prod volume

instance : SFinite baseMeasure := by unfold baseMeasure; infer_instance

/-- Time, position and a pair of incoming velocities. -/
abbrev PairSpace := Base × Vel × Vel

/-- Time and position are restricted only by the open slab. -/
def pairMeasure : Measure PairSpace := baseMeasure.prod (volume.prod volume)

instance : SFinite pairMeasure := by unfold pairMeasure; infer_instance

/-- The complement of the time-one slice has full measure. -/
theorem ae_time : ∀ᵐ z ∂baseMeasure, z.1 ∈ Icc (0 : ℝ) 2 ∧ z.1 ≠ 1 := by
  have h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), t ∈ Icc (0 : ℝ) 2 ∧ t ≠ 1 := by
    have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with t ht hn
    exact ⟨Ioo_subset_Icc_self ht, hn⟩
  exact Measure.quasiMeasurePreserving_fst.ae h

/-- The same null set may be discarded when integrating a pair. -/
theorem ae_pair_time : ∀ᵐ z ∂pairMeasure, z.1.1 ∈ Icc (0 : ℝ) 2 ∧ z.1.1 ≠ 1 :=
  Measure.quasiMeasurePreserving_fst.ae ae_time

/-- The majorant after grouping the variables. -/
def cost (p γ : ℝ) (z : PairSpace) : ℝ :=
  pairCost p γ z.1.1 z.1.2 z.2.1 z.2.2

/-- Absolute integrability on the open time slab, with no spatial cutoff. -/
theorem integrable_cost {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N) :
    Integrable (cost p γ) pairMeasure := by
  have hi := (integrable_pairCost hp.p_gt hp.γ_gt hp.γ_le).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl)
  have hs := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 2))
    (volume : Measure Vel) (volume.prod volume : Measure (Vel × Vel))
  exact (hs.integrable_comp hi.aestronglyMeasurable).mpr hi

/-- Fubini written with the same grouping as the pair integral. -/
theorem integral_slab {G : ℝ × Vel × Vel → ℝ} (hi : IntegrableOn G openSlab) :
    (∫ z in openSlab, G z) = ∫ z, (∫ v, G (z.1, z.2, v)) ∂baseMeasure := by
  have hm : volume.restrict openSlab =
      (volume.restrict (Ioo (0 : ℝ) 2)).prod
        (volume.prod volume : Measure (Vel × Vel)) := by
    change ((volume : Measure ℝ).prod (volume.prod volume : Measure (Vel × Vel))).restrict
      (Ioo (0 : ℝ) 2 ×ˢ univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hs := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 2))
    (volume : Measure Vel) (volume : Measure Vel)
  unfold IntegrableOn at hi
  rw [hm] at hi ⊢
  rw [← hs.integral_comp (MeasurableEquiv.measurableEmbedding _) G]
  exact integral_prod _ ((hs.integrable_comp hi.aestronglyMeasurable).mpr hi)

end Boltzmann.Symmetric
