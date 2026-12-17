module

public import BoltzmannSoft.Plane.Angular.Arcs
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# A Borel density from one circular normalisation

Remark 4 on dimension two, the planar analogue of §1.1, `eq:be` (1.1).
The density need only be nonnegative almost everywhere and normalised
after composition with the cosine at a single axis. To descend from
the circle to the real line, approximate measurable angular sets from
within by compact sets. Their images under the cosine are Borel.
`angular_representative` then gives a globally nonnegative Borel function
with unit angular integral at every incoming direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft.Plane

/-- Projection of a circular direction onto an incoming axis. -/
def axialCosine (e σ : Dir) : ℝ := ⟪e.val, σ.val⟫

/-- The projection is continuous on the circle. -/
theorem continuous_axialCosine (e : Dir) : Continuous (axialCosine e) := by
  unfold axialCosine
  fun_prop

private theorem dir_norm (e : Dir) : ‖e.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using e.property

/-- Rotations show that all projections of the circle have the same law. -/
theorem axialCosine_map (e e' : Dir) :
    scattering.map (axialCosine e) = scattering.map (axialCosine e') := by
  obtain ⟨R, hR⟩ := exists_orthogonal_map ((dir_norm e).trans (dir_norm e').symm)
  have he : axialCosine e = axialCosine e' ∘ rotateDir R := by
    funext σ
    change ⟪e.val, σ.val⟫ = ⟪e'.val, R σ.val⟫
    rw [← hR, R.inner_map_map]
  rw [he, ← Measure.map_map (continuous_axialCosine e').measurable (measurable_rotateDir R),
    (rotateDir_preserving R).map_eq]

private theorem compact_images (e : Dir) {s : Set ℝ}
    (hs : NullMeasurableSet (axialCosine e ⁻¹' s) scattering) :
    ∃ t ⊆ s, MeasurableSet t ∧ axialCosine e ⁻¹' t =ᵐ[scattering] axialCosine e ⁻¹' s := by
  obtain ⟨u, hu, hm, he⟩ := hs.exists_measurable_subset_ae_eq
  choose K hK hC hε using fun i : ℕ => hm.exists_isCompact_sdiff_lt
    (measure_ne_top scattering u) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top i)).ne'
  let t := ⋃ i, axialCosine e '' K i
  have hts : t ⊆ s := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact hu (hK i hy)
  have ht : MeasurableSet t := MeasurableSet.iUnion fun i =>
    ((hC i).image (continuous_axialCosine e)).measurableSet
  have h : u ≤ᵐ[scattering] axialCosine e ⁻¹' t := by
    apply ae_subset.mpr
    refine le_antisymm (ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
      (Eventually.of_forall fun i => ?_)) bot_le
    refine (measure_mono ?_).trans (hε i).le
    exact fun y hy => ⟨hy.1, fun h => hy.2 (mem_iUnion.mpr ⟨i, y, h, rfl⟩)⟩
  refine ⟨t, hts, ht, ?_⟩
  filter_upwards [he, h] with σ hσ h'
  exact ⟨fun hσ' => hts hσ', fun hσ' => h' (hσ.mpr hσ')⟩

private theorem descent (e : Dir) {b : ℝ → ℝ}
    (hb : AEMeasurable (fun σ => b (axialCosine e σ)) scattering) :
    AEMeasurable b (scattering.map (axialCosine e)) := by
  apply NullMeasurable.aemeasurable
  intro s hs
  obtain ⟨u, hu, hmu, heu⟩ := compact_images e (s := b ⁻¹' s) (hb.nullMeasurable hs)
  obtain ⟨v, hv, hmv, hev⟩ := compact_images e (s := b ⁻¹' sᶜ) (hb.nullMeasurable hs.compl)
  have h : ∀ᵐ x ∂scattering.map (axialCosine e), x ∈ u ∪ v := by
    refine (ae_map_iff (continuous_axialCosine e).measurable.aemeasurable
      (hmu.union hmv)).mpr ?_
    filter_upwards [heu, hev] with σ hσ hσ'
    rcases em (b (axialCosine e σ) ∈ s) with h | h
    · exact Or.inl (hσ.mpr h)
    · exact Or.inr (hσ'.mpr h)
  refine ⟨u, hmu, ?_⟩
  filter_upwards [h] with x hx
  exact ⟨fun h => hx.resolve_right (fun hv' => hv hv' h), fun h => hu h⟩

/-- The raw law for one axis determines an admissible Borel representative
up to null sets of the projected circular measure. -/
theorem angular_representative (e : Dir) {b : ℝ → ℝ}
    (hn : ∀ᵐ σ ∂scattering, 0 ≤ b (axialCosine e σ))
    (hb : (∫ σ, b (axialCosine e σ) ∂scattering) = 1) :
    ∃ B : AngularKernel, b =ᵐ[scattering.map (axialCosine e)] B.density := by
  have hm := descent e (b := b)
    (Integrable.of_integral_ne_zero (hb.trans_ne one_ne_zero)).aemeasurable
  let b' := fun μ => max 0 (hm.mk b μ)
  have hc := (continuous_axialCosine e).measurable.aemeasurable (μ := scattering)
  have hg : ∀ᵐ μ ∂scattering.map (axialCosine e), 0 ≤ hm.mk b μ := by
    refine (ae_map_iff hc (measurableSet_le measurable_const hm.measurable_mk)).mpr ?_
    filter_upwards [hn, ae_of_ae_map hc hm.ae_eq_mk] with σ h h'
    exact h.trans_eq h'
  have he : b =ᵐ[scattering.map (axialCosine e)] b' := by
    filter_upwards [hm.ae_eq_mk, hg] with μ h h'
    exact h.trans (max_eq_right h').symm
  have hi : ∀ v : Dir, (∫ σ, b' ⟪v.val, σ.val⟫ ∂scattering) = 1 := by
    intro v
    refine (integral_change_axis b' ((dir_norm v).trans (dir_norm e).symm)).trans ?_
    have he' : (fun σ => b' (axialCosine e σ)) =ᵐ[scattering] (fun σ => b (axialCosine e σ)) :=
      ae_of_ae_map hc (p := fun μ => b' μ = b μ) he.symm
    exact (integral_congr_ae he').trans hb
  exact ⟨⟨b', measurable_const.max hm.measurable_mk, fun _ => le_max_left _ _, hi⟩, he⟩

end BoltzmannSoft.Plane
