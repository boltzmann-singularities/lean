module

public import Landau.Threshold.Weighted
public import Landau.Diffusion.Change

/-!
# Application of the threshold to the free collision matrix

In Remark 2 (`rem:threshold`), a spatial essential supremum is the
natural quantity for general data. Point evaluation along a velocity
graph additionally requires a representative. For continuous data we
deduce absolute convergence of the actual collision matrix (1.1)
after free transport at every time and phase point. At the endpoint,
the focusing datum (1.2) fails this conclusion at time one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
namespace Landau.Threshold

variable {F : Phase → ℝ} {m σ ε : ℝ}

/-- The translated Coulomb singularity times a continuous density is
integrable on every compact velocity set. -/
theorem compact_potential {f : Vel → ℝ} (hf : Continuous f) (v : Vel)
    {K : Set Vel} (hK : IsCompact K) :
    IntegrableOn (fun w => ‖v - w‖⁻¹ * f w) K := by
  have h : LocallyIntegrable (fun u : Vel => ‖u‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by norm_num [Vel])
      (by norm_num [Vel]) (.of_forall fun u => ?_) measurable_norm.inv.aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg_one]
  have hsub : Continuous (fun u : Vel => v - u) := continuous_const.sub continuous_id'
  have hi := (h.mul_continuous (hf.comp hsub)).integrableOn_isCompact (hK.image hsub)
  have he := (Measure.measurePreserving_sub_left volume v).integrableOn_image
    (MeasurableEquiv.subLeft v).measurableEmbedding (s := K) (f := fun u => ‖u‖⁻¹ * f (v - u))
  simpa only [Function.comp_def, sub_sub_cancel] using he.mp hi

/-- For large velocities, every graph samples at most twice the free tail
when the spatial representatives are continuous. -/
theorem graph_tail_le (hf : ∀ w : Vel, Continuous (fun x => F (x, w))) (u : Vel → Vel) (v : Vel) :
    (∫⁻ w in exterior (1 + 2 * ‖v‖), ‖‖v - w‖⁻¹ * F (u w, w)‖ₑ) ≤
      ENNReal.ofReal 2 * freeTail F := by
  unfold freeTail
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : exterior (1 + 2 * ‖v‖) ⊆ exterior 1 := fun w hw =>
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * ‖v‖)).trans_lt hw
  refine le_trans ?_ (lintegral_mono_set hsub)
  refine lintegral_mono_ae ?_
  filter_upwards [self_mem_ae_restrict (measurableSet_exterior _)] with w hw
  have hw' : 1 + 2 * ‖v‖ < ‖w‖ := hw
  have hw₀ : 0 < ‖w‖ := lt_trans (by positivity) hw'
  have hdist : ‖w‖ / 2 ≤ ‖v - w‖ := by
    rw [norm_sub_rev]
    linarith only [hw', norm_sub_norm_le w v]
  have hinv : ‖v - w‖⁻¹ ≤ 2 * ‖w‖⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv]
    exact (one_div_le_one_div_of_le (by positivity) hdist).trans_eq (by ring)
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : 0 ≤ ‖v - w‖⁻¹),
    ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) (le_sectionSup (hf w) (u w))

/-- Finiteness of the tail gives a well-defined collision matrix for
the restriction of continuous data to any continuous velocity graph. -/
theorem finiteCollision_of_freeTail (hf : Continuous F) (hj : freeTail F < ⊤)
    {u : Vel → Vel} (hu : Continuous u) (v : Vel) : FiniteCollision (fun w => F (u w, w)) v := by
  have hc : Continuous (fun w => F (u w, w)) := hf.comp (hu.prodMk continuous_id')
  apply (finiteCollision_iff hc.measurable).mpr
  have hi : IntegrableOn (fun w => ‖v - w‖⁻¹ * F (u w, w)) (exterior (1 + 2 * ‖v‖)) := by
    have hm : Measurable (fun w => ‖v - w‖⁻¹ * F (u w, w)) :=
      (measurable_const.sub measurable_id).norm.inv.mul hc.measurable
    refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    exact (graph_tail_le (fun w => hf.comp (continuous_id'.prodMk continuous_const)) u v).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj)
  have hk := compact_potential hc v (isCompact_closedBall (0 : Vel) (1 + 2 * ‖v‖))
  rw [← compl_exterior] at hk
  simpa only [union_compl_self, integrableOn_univ] using hi.union hk

/-- For continuous data of finite absolute energy and spatial Sobolev
order σ > 2 in L² of velocity, the collision matrix of free transport
is absolutely convergent at every time and phase point. -/
theorem free_collision_exponent_two (hσ : 2 < σ) (hf : Continuous F)
    (he : Integrable (energyDensity F)) (hs : Integrable (sobolevDensity σ F))
    (t : ℝ) (x v : Vel) : FiniteCollision (fun w => F (x - t • w, w)) v :=
  finiteCollision_of_freeTail hf (freeTail_lt_top hσ he hs)
    (u := fun w => x - t • w) (by fun_prop) v

/-- The velocity weight criterion of §1.3 gives the same conclusion
without needing the Sobolev or energy hypotheses. -/
theorem free_collision_weight (hm : 2 < m) (hf : Continuous F) (hu : velocitySup m F < ⊤)
    (t : ℝ) (x v : Vel) : FiniteCollision (fun w => F (x - t • w, w)) v :=
  finiteCollision_of_freeTail hf ((freeTail_velocitySup hm F).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)) (u := fun w => x - t • w) (by fun_prop) v

/-- At the endpoint the collision matrix of the free focusing family
fails absolute convergence at the focus itself. -/
theorem not_finiteCollision_focus (hε : 0 < ε) : ¬ FiniteCollision (free ε 1 0) 0 := by
  intro hi
  exact not_integrable_coulomb_datum hε (by
    simpa only [zero_sub, norm_neg, free_focusing] using hi.potential)

end Landau.Threshold
