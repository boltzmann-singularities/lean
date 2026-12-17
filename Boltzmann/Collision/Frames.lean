module

public import Boltzmann.Collision.Azimuth
public import Boltzmann.Collision.Isotropic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The law of the orthonormal pair

The step in §2 (`eq:change` (2.1)) that rotates a pair of directions requires
invariance of their joint law. `frameLaw` first draws a uniform sphere
direction and then an azimuth in its perpendicular plane. Two reflections
give transitivity on `frames`, so `eq_of_isotropic` proves that every
equivariant transformation preserving orthonormality preserves the law.
In particular this applies to the exchange of perpendicular variables
in `eq:large` and to the half-angle rotation in the gain.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Metric Submodule
open scoped RealInnerProductSpace ENNReal

/-- Set of ordered pairs of orthogonal unit vectors. -/
def frames : Set (Vel × Vel) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}

/-- The set of pairs is Borel. -/
theorem measurableSet_frames : MeasurableSet frames :=
  (isClosed_eq continuous_fst.norm continuous_const).measurableSet.inter
    ((isClosed_eq continuous_snd.norm continuous_const).measurableSet.inter
      (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).measurableSet)

/-- A common orthogonal transformation sends any frame to any other. -/
theorem frames_transitive {x y : Vel × Vel} (hx : x ∈ frames) (hy : y ∈ frames) :
    ∃ T : Vel ≃ₗᵢ[ℝ] Vel, Prod.map T T x = y := by
  let U := (ℝ ∙ (x.1 - y.1))ᗮ.reflection
  have hu : U x.1 = y.1 := reflection_sub (hx.1.trans hy.1.symm)
  let V := (ℝ ∙ (U x.2 - y.2))ᗮ.reflection
  have hv : V (U x.2) = y.2 := reflection_sub ((U.norm_map x.2).trans (hx.2.1.trans hy.2.1.symm))
  have hf : V y.1 = y.1 := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hy.2.2, ← hu,
      U.inner_map_map, hx.2.2, sub_zero]
  exact ⟨U.trans V, Prod.ext (show V (U x.1) = y.1 by rw [hu, hf]) hv⟩

/-- A sphere sample together with a projected and normalised ball sample. -/
def makeFrame (p : Vel × Vel) : Vel × Vel := (p.1, tangentDir p.1 p.2)

/-- Measurability of orthogonalisation. -/
theorem measurable_makeFrame : Measurable makeFrame :=
  measurable_fst.prodMk measurable_tangentDir

/-- Joint distribution of the two directions in the polar representation. -/
def frameLaw : Measure (Vel × Vel) := ((azimuth 0).prod ballLaw).map makeFrame

instance : IsProbabilityMeasure frameLaw := by
  unfold frameLaw
  infer_instance

/-- Almost every sample is a frame. -/
theorem ae_frameLaw : ∀ᵐ p ∂frameLaw, p ∈ frames := by
  apply (ae_map_iff (p := fun p => p ∈ frames) measurable_makeFrame.aemeasurable
    measurableSet_frames).mpr
  apply (Measure.ae_prod_iff_ae_ae (p := fun p => makeFrame p ∈ frames)
    (measurable_makeFrame measurableSet_frames)).mpr
  filter_upwards [ae_azimuth 0] with e he
  have hm : MeasurableSet {ω : Vel | ‖ω‖ = 1 ∧ ⟪e, ω⟫ = 0} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have ha := (ae_map_iff (measurable_tangentDir_left e).aemeasurable hm).mp (ae_azimuth e)
  exact ha.mono fun y hy => ⟨he.1, hy⟩

/-- Angular disintegration of the law of frames. -/
theorem lintegral_frameLaw {F : Vel × Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂frameLaw) = ∫⁻ e, ∫⁻ ω, F (e, ω) ∂azimuth e ∂azimuth 0 := by
  rw [frameLaw, lintegral_map hF measurable_makeFrame,
    lintegral_prod (fun p => F (makeFrame p)) (hF.comp measurable_makeFrame).aemeasurable]
  apply lintegral_congr
  intro e
  exact (lintegral_map (f := fun ω => F (e, ω))
    (hF.comp (measurable_const.prodMk measurable_id)) (measurable_tangentDir_left e)).symm

/-- Joint measurability after averaging in an azimuth with varying axis. -/
theorem measurable_lintegral_azimuth {X : Type*} [MeasurableSpace X]
    {e : X → Vel} (he : Measurable e) {F : X → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫⁻ ω, F x ω ∂azimuth (e x)) := by
  have h (x : X) : (∫⁻ ω, F x ω ∂azimuth (e x)) = ∫⁻ y, F x (tangentDir (e x) y) ∂ballLaw :=
    lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) (measurable_tangentDir_left _)
  simp_rw [h]
  exact (hF.comp (measurable_fst.prodMk (measurable_tangentDir.comp
    ((he.comp measurable_fst).prodMk measurable_snd)))).lintegral_prod_right'

/-- Common rotations and reflections preserve the frame law. -/
theorem preserve_frameLaw (T : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving (Prod.map T T) frameLaw frameLaw := by
  have hT : MeasurePreserving T (azimuth 0) (azimuth 0) := by
    simpa only [map_zero] using map_azimuth T 0
  have hp := hT.prod (preserve_ballLaw T)
  have heq : Prod.map T T ∘ makeFrame = makeFrame ∘ Prod.map T T := by
    funext p
    simp only [Function.comp_apply, makeFrame, Prod.map, tangentDir_map]
  refine ⟨hp.measurable, ?_⟩
  rw [frameLaw, Measure.map_map hp.measurable measurable_makeFrame, heq,
    ← Measure.map_map measurable_makeFrame hp.measurable, hp.map_eq]

/-- Equivariant maps of orthonormal pairs preserve their law. -/
theorem frameLaw_equivariant {R : Vel × Vel → Vel × Vel}
    (hm : Measurable R) (hr : MapsTo R frames frames)
    (he : ∀ (T : Vel ≃ₗᵢ[ℝ] Vel) p, Prod.map T T (R p) = R (Prod.map T T p)) :
    MeasurePreserving R frameLaw frameLaw := by
  refine ⟨hm, eq_of_isotropic ?_ ae_frameLaw ?_⟩
  · apply (ae_map_iff (p := fun p => p ∈ frames) hm.aemeasurable measurableSet_frames).mpr
    exact ae_frameLaw.mono fun _ hp => hr hp
  intro x hx y hy
  obtain ⟨T, hT⟩ := frames_transitive hx hy
  have hp := preserve_frameLaw T
  refine ⟨_, T.isometry.prodMap T.isometry, hT, ⟨hp.measurable, ?_⟩, hp⟩
  have h : Prod.map T T ∘ R = R ∘ Prod.map T T := funext (he T)
  rw [Measure.map_map hp.measurable hm, h, ← Measure.map_map hm hp.measurable, hp.map_eq]

/-- Exchange of the axial and azimuthal directions for `eq:large`. -/
theorem preserve_frameLaw_swap : MeasurePreserving Prod.swap frameLaw frameLaw := by
  apply frameLaw_equivariant measurable_swap _ (fun _ _ => rfl)
  intro p hp
  exact ⟨hp.2.1, hp.1, (real_inner_comm _ _).trans hp.2.2⟩

/-- Swapping the two orthogonal directions under the two normalised averages. -/
theorem lintegral_azimuth_swap {F : Vel → Vel → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ e, ∫⁻ ω, F e ω ∂azimuth e ∂azimuth 0) =
      ∫⁻ ω, ∫⁻ e, F e ω ∂azimuth ω ∂azimuth 0 := by
  exact (lintegral_frameLaw hF).symm.trans
    ((preserve_frameLaw_swap.lintegral_comp hF).symm.trans
      (lintegral_frameLaw (hF.comp measurable_swap)))

end Boltzmann
