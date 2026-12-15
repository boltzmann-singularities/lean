module

public import BoltzmannBlowup.Fluid.GainCompact.Angle
public import BoltzmannBlowup.Collision.Radial
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.CompactOpen

/-!
# The kernel of the squared angular average

For Remark 4 after `sec:conclude`, restrict the incoming relative
speed to a bounded interval. After integration in the incoming partner,
the angular average is convolution against a finite measure. The radial
formula for the outgoing velocity shows that this measure is absolutely
continuous, so its translations are continuous in total variation.
The main declarations are `translate_l1` and `test_translate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.GainCompact

/-- Outgoing displacement with the first incoming particle at rest. -/
def impact (p : CollisionSpace) : Vel := postW 0 p.1 p.2.val

/-- Measurability of the displacement. -/
theorem measurable_impact : Measurable impact := by unfold impact postW; fun_prop

/-- Every null set has null inverse image under the collision displacement. -/
theorem impact_ac : collisionMeasure.map impact ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs he => ?_
  let F (z : Vel) (_ : ℝ) := s.indicator (fun _ => (1 : ℝ≥0∞)) z
  have hm : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hs).comp measurable_fst
  rw [← one_mul ((collisionMeasure.map impact) s),
    ← lintegral_indicator_const hs, lintegral_map (measurable_const.indicator hs) measurable_impact]
  refine (lintegral_postW 0 hm).trans ?_
  refine Eq.trans ?_ (lintegral_zero (μ := (volume : Measure Vel)))
  apply lintegral_congr_ae
  have hn : ∀ᵐ z ∂volume, z ∉ s := by simpa only [ae_iff, not_not, ofPred_mem_eq] using he
  filter_upwards [hn] with z hz
  simp [F, hz]

/-- The finite kernel corresponding to incoming relative speed at most `D`. -/
def kernel (D : ℝ) : Measure Vel :=
  ((volume.restrict (closedBall (0 : Vel) D)).prod scattering).map impact

private theorem restricted_finite (D : ℝ) :
    IsFiniteMeasure (volume.restrict (closedBall (0 : Vel) D)) :=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

/-- Finiteness of the image of a bounded velocity region and probability angles. -/
instance instIsFiniteMeasureVelKernel (D : ℝ) : IsFiniteMeasure (kernel D) := by
  have := restricted_finite D
  exact Measure.isFiniteMeasure_map _ _

/-- The speed restriction does not affect absolute continuity. -/
theorem kernel_ac (D : ℝ) : kernel D ≪ volume :=
  ((Measure.absolutelyContinuous_restrict.prod Measure.AbsolutelyContinuous.rfl).map
    measurable_impact).trans impact_ac

/-- Cutoff by relative speed in the angular average. -/
def limited (D : ℝ) (h : Vel → ℝ) (q : Vel × Vel) : ℝ :=
  if ‖q.1 - q.2‖ ≤ D then angle h q else 0

/-- Integration in the incoming partner gives convolution with the kernel. -/
theorem limited_integral (D : ℝ) {h : Vel → ℝ} {A : ℝ} (hm : Measurable h)
    (hb : ∀ v, |h v| ≤ A) (v : Vel) :
    (∫ w, limited D h (v,w)) = ∫ z, h (v + z) ∂kernel D := by
  have := restricted_finite D
  let m := (volume.restrict (closedBall (0 : Vel) D)).prod scattering
  have hi : Integrable (fun p => h (v + impact p)) m := by
    apply (integrable_const A).mono'
    · exact (hm.comp (measurable_impact.const_add _)).aestronglyMeasurable
    · exact ae_of_all _ fun p => hb _
  have he (p : CollisionSpace) :
      v + impact p = postW v (v + p.1) p.2.val := by
    rw [impact, postW, postW, zero_add, zero_sub, norm_neg, norm_sub_rev v,
      add_sub_cancel_left]
    module
  rw [kernel, integral_map_of_stronglyMeasurable measurable_impact
    (show StronglyMeasurable (fun z => h (v + z)) from
      (hm.comp (measurable_const.add measurable_id)).stronglyMeasurable)]
  refine Eq.trans ?_ (integral_prod _ hi).symm
  rw [← integral_add_left_eq_self (fun w => limited D h (v,w)) v,
    ← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [limited, norm_sub_rev v (v + w), add_sub_cancel_left, angle_postW,
    Set.indicator, mem_closedBall, dist_zero_right, he]

/-- Strong continuity of translating an integrable function in velocity. -/
theorem translate_l1 {g : Vel → ℝ} (hg : Integrable g) :
    Tendsto (fun a : Vel => ∫ z, |g (z + a) - g z|) (𝓝 0) (𝓝 0) := by
  let d : Vel → C(Vel, Vel) := fun a => ⟨fun z => z + a, by fun_prop⟩
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Vel × Vel => p.2 + p.1)
    fun_prop
  have hp : ∀ a, MeasurePreserving (d a) volume volume :=
    measurePreserving_add_right volume
  have hg' := memLp_one_iff_integrable.mpr hg
  have h : Continuous (fun a => Lp.compMeasurePreserving (d a) (hp a) (hg'.toLp g)) :=
    continuous_const.compMeasurePreservingLp hd hp (by simp)
  have ht := tendsto_iff_dist_tendsto_zero.mp (h.tendsto 0)
  refine ht.congr fun a => ?_
  rw [dist_eq_norm, Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving,
    ← MemLp.toLp_sub]
  have hi : Integrable (g ∘ d a - g ∘ d 0) :=
    (hg.comp_add_right a).sub (hg.comp_add_right (0 : Vel))
  change ‖hi.toL1 _‖ = _
  rw [L1.norm_of_fun_eq_integral_norm]
  simp [d]

/-- Translation of a finite absolutely continuous measure, tested against the unit ball of L∞. -/
theorem test_translate {μ : Measure Vel} [IsFiniteMeasure μ] (hμ : μ ≪ volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : Vel), ∀ u : Vel → ℝ, Measurable u → (∀ z, |u z| ≤ 1) →
      |∫ z, u (z - a) - u z ∂μ| ≤ δ := by
  let g := fun z => (μ.rnDeriv volume z).toReal
  have hg : Integrable g := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv
    (measure_ne_top μ _))
  filter_upwards [(translate_l1 hg).eventually (gt_mem_nhds hδ)] with a ha u hm hu
  have hb : ∀ᵐ z ∂volume, ‖u z‖ ≤ 1 := .of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hu z
  have hi := hg.mul_bdd hm.aestronglyMeasurable hb
  have hi' := (hg.comp_add_right a).mul_bdd hm.aestronglyMeasurable hb
  have hi'' := hg.mul_bdd (hm.comp (measurable_id.sub_const a)).aestronglyMeasurable
    (c := 1) (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu _)
  dsimp only [Function.comp_apply, id_eq] at hi''
  have he : (∫ z, u (z - a) - u z ∂μ) = ∫ z, (g (z + a) - g z) * u z := by
    rw [← integral_toReal_rnDeriv_mul hμ]
    change (∫ z, g z * (u (z - a) - u z)) = _
    simp only [mul_sub, sub_mul]
    rw [integral_sub hi'' hi, integral_sub hi' hi]
    congr 1
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun z => g z * u (z - a)) a (μ := volume)).symm
  rw [he]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (((hg.comp_add_right a).sub hg).mul_bdd hm.aestronglyMeasurable hb).abs
    ((hg.comp_add_right a).sub hg).abs (fun z => ?_)).trans ha.le)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu z)

end BoltzmannBlowup.Fluid.GainCompact
