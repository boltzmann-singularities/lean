module

public import Boltzmann.Angular.Area.Coordinates

/-!
# Azimuth in a prescribed latitude band

Section 1, `eq:boltz`. Restricting a uniform direction to any measurable
set of cosines leaves the law invariant under orthogonal transformations
fixing the axis. By transitivity on the perpendicular circle this forces
the projected direction to have precisely the stated azimuth law.

Equation (1.1) (`eq:boltz`). See `Area.preserve_projected` and `Area.projected_eq`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Area
open MeasureTheory Set Filter Submodule
open scoped ENNReal RealInnerProductSpace

/-- Uniform directions restricted to a measurable set of cosines. -/
def band (e : Vel) (S : Set ℝ) : Measure Vel :=
  (azimuth 0).restrict ((fun z => ⟪e,z⟫) ⁻¹' S)

/-- Transverse projection of the restricted measure. -/
def projected (e : Vel) (S : Set ℝ) : Measure Vel :=
  (band e S).map (tangentDir e)

variable {e : Vel} {S : Set ℝ}

/-- The total mass of the projection is the probability of the cosine band. -/
theorem projected_univ (he : ‖e‖ = 1) (hS : MeasurableSet S) :
    projected e S univ = latitude S := by
  rw [projected, Measure.map_apply (measurable_tangentDir_left e) MeasurableSet.univ,
    preimage_univ, band, Measure.restrict_apply_univ, ← map_latitude he,
    Measure.map_apply (show Measurable (fun z => ⟪e,z⟫) from
      (continuous_const.inner continuous_id).measurable) hS]

/-- The projected directions lie on the unit circle perpendicular to e. -/
theorem ae_projected (he : ‖e‖ = 1) (S : Set ℝ) :
    ∀ᵐ y ∂projected e S, ‖y‖ = 1 ∧ ⟪e, y⟫ = 0 := by
  apply (ae_map_iff (measurable_tangentDir_left e).aemeasurable
    ((isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet)).mpr
  filter_upwards [ae_restrict_of_ae (ae_transverse he)] with z hz
  exact ⟨hz, tangentDir_inner _ _⟩

/-- Orthogonal maps that fix the axis preserve each band. -/
theorem preserve_band (hS : MeasurableSet S) (T : Vel ≃ₗᵢ[ℝ] Vel) (hT : T e = e) :
    MeasurePreserving T (band e S) (band e S) := by
  have hm : Measurable (fun z => ⟪e,z⟫) := (continuous_const.inner continuous_id).measurable
  have h := (preserves_uniform T).restrict_preimage (hS.preimage hm)
  have h' : T ⁻¹' ((fun z => ⟪e,z⟫) ⁻¹' S) = (fun z => ⟪e,z⟫) ⁻¹' S := by
    ext z
    have hi : ⟪e,T z⟫ = ⟪e,z⟫ := by simpa only [hT] using T.inner_map_map e z
    simp only [mem_preimage, hi]
  rw [h'] at h
  exact h

/-- Orthogonal maps that fix the axis also preserve the projected law. -/
theorem preserve_projected (hS : MeasurableSet S) (T : Vel ≃ₗᵢ[ℝ] Vel) (hT : T e = e) :
    MeasurePreserving T (projected e S) (projected e S) := by
  refine ⟨T.continuous.measurable, ?_⟩
  have heq : T ∘ tangentDir e = tangentDir e ∘ T := funext fun y => by
    simpa only [Function.comp_apply, hT] using (tangentDir_map T e y).symm
  rw [projected, Measure.map_map T.continuous.measurable (measurable_tangentDir_left e),
    heq, ← Measure.map_map (measurable_tangentDir_left e) T.continuous.measurable,
    (preserve_band hS T hT).map_eq]

/-- The conditional azimuth is uniform, with no dependence on the band.
The formulation as an equality of finite measures includes null bands. -/
theorem projected_eq (he : ‖e‖ = 1) (hS : MeasurableSet S) :
    projected e S = latitude S • azimuth e := by
  have hmass := projected_univ he hS
  by_cases h₀ : latitude S = 0
  · rw [h₀, zero_smul]
    exact Measure.measure_univ_eq_zero.mp (hmass.trans h₀)
  let ν := (latitude S)⁻¹ • projected e S
  have hfin := measure_ne_top latitude S
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl, smul_apply, smul_eq_mul, hmass, ENNReal.inv_mul_cancel h₀ hfin]
  have hs : ∀ᵐ y ∂ν, ‖y‖ = 1 ∧ ⟪e,y⟫ = 0 :=
    Measure.ae_smul_measure (ae_projected he S) _
  have hν : ν = azimuth e := by
    apply eq_of_isotropic (S := {y : Vel | ‖y‖ = 1 ∧ ⟪e,y⟫ = 0}) hs (ae_azimuth e)
    intro x hx y hy
    let T := (ℝ ∙ (x-y))ᗮ.reflection
    have ht : T e = e := by
      apply reflection_mem_subspace_eq_self
      rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hx.2, hy.2, sub_zero]
    refine ⟨T, T.isometry, reflection_sub (hx.1.trans hy.1.symm),
      ⟨T.continuous.measurable, ?_⟩, ?_⟩
    · unfold ν
      rw [Measure.map_smul, (preserve_projected hS T ht).map_eq]
      exact T.continuous.measurable.aemeasurable
    · simpa only [ht] using map_azimuth T e
  rw [← hν, show ν = (latitude S)⁻¹ • projected e S from rfl, smul_smul,
    ENNReal.mul_inv_cancel h₀ hfin, one_smul]

end Boltzmann.Area
