module

public import Boltzmann.Construction.Dissipation
public import Boltzmann.Construction.Rescaling

/-!
# Compressing a jump in the quadratic form

For the segment argument in (4.8) `eq:cross`, lift the angular law's rescaling
inequality to the full product measure and restrict its image to the dissipative
velocity ball.

Main declarations
* `crossSamples`
* `compress`
* `cross_rescaling`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry Fixed

/-- Simultaneous angular and velocity cutoff for absorption by dissipation. -/
def crossSamples (δ d : ℝ) (x v : Vel) : Set Sample :=
  smallSamples δ x v ∩ {u | u.2.1 ∈ Ioc 0 d}

/-- The two restrictions defining the cross term are measurable. -/
theorem measurableSet_crossSamples (δ d : ℝ) (x v : Vel) :
    MeasurableSet (crossSamples δ d x v) :=
  (measurableSet_smallSamples δ x v).inter (measurable_snd.fst measurableSet_Ioc)

/-- Rescale the angular variable without changing the relative velocity or direction. -/
def compress (a : ℝ) (u : Sample) : Sample := (u.1, a * u.2.1, u.2.2)

/-- The angular rescaling is measurable. -/
theorem measurable_compress (a : ℝ) : Measurable (compress a) := by
  unfold compress
  fun_prop

/-- The rescaled jump lands at the corresponding point of the segment. -/
theorem offset_compress (a : ℝ) (u : Sample) : offset (compress a u) = a • offset u := by
  simp only [offset, compress, smul_smul, mul_left_comm]

private theorem sampleLaw_angular (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℝ) :
    (sampleLaw μ).restrict {u | u.2.1 ∈ Ioc 0 d} = sampleLaw (μ.restrict (Ioc 0 d)) := by
  have he : {u : Sample | u.2.1 ∈ Ioc 0 d} = univ ×ˢ (Ioc (0 : ℝ) d ×ˢ univ) := by
    ext
    simp
  rw [he, sampleLaw, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_univ]
  rfl

private theorem sampleLaw_compress {a k : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Measure.map (fun r => a*r) μ ≤ ENNReal.ofReal k • μ) :
    Measure.map (compress a) (sampleLaw μ) ≤ ENNReal.ofReal k • sampleLaw μ := by
  have hm : Measurable (fun r : ℝ => a*r) := measurable_const.mul measurable_id
  change Measure.map (Prod.map id (Prod.map (fun r : ℝ => a*r) id))
    (volume.prod (μ.prod ballLaw)) ≤ ENNReal.ofReal k • volume.prod (μ.prod ballLaw)
  rw [← Measure.map_prod_map _ _ measurable_id (hm.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id, Measure.map_id,
    ← Measure.prod_smul_right, ← Measure.prod_smul_left]
  exact Measure.prod_mono le_rfl (Measure.prod_mono h le_rfl)

/-- The segment measure is dominated uniformly in the fixed approximation,
with only the integrable square-root singularity after Cauchy–Schwarz. -/
theorem cross_rescaling {s : ℝ} (A : AngularLaw s true) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, ∀ δ : ℝ, δ ≤ 1/16 → ∀ x v, ∀ a ∈ Ioc (0 : ℝ) 1,
    Measure.map (compress a) ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) ≤
      ENNReal.ofReal (K/a) • (sampleLaw (A.μn n)).restrict (smallSamples (1/16) x v) := by
  obtain ⟨d, hd, K, hK, h⟩ := A.map_μn_rescaling
  refine ⟨d, hd, K, hK, fun n δ hδ x v a ha => ?_⟩
  have hs := sampleLaw_compress (h n d le_rfl a ha)
  have hs' : Measure.map (compress a) ((sampleLaw (A.μn n)).restrict
      (crossSamples δ d x v)) ≤ ENNReal.ofReal (K/a) • sampleLaw (A.μn n) := by
    apply le_trans _ (hs.trans ?_)
    · rw [← sampleLaw_angular]
      exact Measure.map_mono (Measure.restrict_mono inter_subset_right le_rfl)
        (measurable_compress a)
    · rw [← sampleLaw_angular]
      rw [← Measure.restrict_smul]
      exact Measure.restrict_le_self
  rw [← Measure.restrict_smul]
  refine le_trans ?_ (Measure.restrict_mono (Subset.refl _) hs')
  rw [Measure.restrict_map (measurable_compress a) (measurableSet_smallSamples _ _ _),
    Measure.restrict_restrict (measurableSet_smallSamples _ _ _ |>.preimage (measurable_compress a))]
  refine Measure.map_mono (Measure.restrict_mono ?_ le_rfl) (measurable_compress a)
  intro u hu
  refine ⟨⟨mul_pos ha.1 hu.1.1, ?_⟩, hu⟩
  change ‖u.1‖ * (a * u.2.1) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hu.1.1.le ha.2)
    (norm_nonneg u.1)).trans (hu.1.2.trans (mul_le_mul_of_nonneg_right hδ (L_pos x v).le))

end Boltzmann
