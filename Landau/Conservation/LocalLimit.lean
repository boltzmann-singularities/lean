module

public import Landau.Conservation.LocalTruncation
public import Landau.Conservation.Statement

/-!
# Conservation by removal of the spatial cut-off

Section 4.1. The local flux contracted against the cut-off gradient
tends to zero in spatial L¹ uniformly on each closed time slab. The
same holds for the time integral of the signed boundary term. This
gives a second proof of conservation using the local laws in the
physical coordinates of (1.1) (`eq:Landau`).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Landau

namespace Conservation

/-- Removal of the spatial cut-off from any absolutely convergent moment. -/
theorem cutoffMoment_limit {f : Gas} {p : Invariant} {t : ℝ}
    (hi : Integrable (fun z : Phase => p.test z.2 * f t z.1 z.2) (volume.prod volume)) :
    Tendsto (fun J => cutoffMoment f p J t) atTop
      (𝓝 (∫ z : Phase, p.test z.2 * f t z.1 z.2 ∂volume.prod volume)) := by
  let F := fun z : Phase => p.test z.2 * f t z.1 z.2
  let G := fun J (z : Phase) => spatialCutoff J z.1 * F z
  have hb (J : ℝ) (z : Phase) : ‖G J z‖ ≤ ‖F z‖ := by
    rw [show G J z = spatialCutoff J z.1 * F z from rfl, norm_mul,
      Real.norm_of_nonneg (spatialCutoff_mem J z.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (spatialCutoff_mem J z.1).2
  have hG (J : ℝ) : Integrable (G J) (volume.prod volume) :=
    hi.norm.mono' ((((spatialCutoff_smooth J).continuous.comp continuous_fst).aestronglyMeasurable)
      |>.mul hi.aestronglyMeasurable) (.of_forall (hb J))
  have hl (z : Phase) : Tendsto (fun J => G J z) atTop (𝓝 (F z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖z.1‖] with J hJ
    simp only [G, spatialCutoff_one ((norm_nonneg _).trans_lt hJ) hJ.le, one_mul]
  have h := tendsto_integral_filter_of_dominated_convergence (F := G) (f := F)
    (fun z => ‖F z‖) (.of_forall fun J => (hG J).aestronglyMeasurable)
    (.of_forall fun J => .of_forall (hb J)) hi.norm (.of_forall hl)
  refine h.congr' (.of_forall fun J => ?_)
  rw [integral_prod _ (hG J)]
  simp only [G, F, cutoffMoment, localMoment, integral_const_mul]

end Conservation

namespace Controlled

open Conservation

variable {ε T t J : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Integrability in x of the local flux contracted against the gradient
of the cut-off. -/
theorem integrable_boundaryFlux (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    Integrable (boundaryFlux (physical ε g) p J t) := by
  simpa only [hg.integral_cutoffFlux_velocity ht] using
    (hg.integrable_cutoffFlux ht p hJ).integral_prod_left

/-- The boundary term of the local law tends to zero in spatial L¹,
uniformly up to every pre-focusing endpoint. -/
theorem boundaryFlux_abs_tendsto (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) :
    TendstoUniformlyOn
      (fun J t => ∫ x, |boundaryFlux (physical ε g) p J t x|)
      (fun _ => 0) atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [eventually_ge_atTop 1,
    Metric.tendstoUniformlyOn_iff.mp (hg.cutoffFlux_abs_tendsto hT p) δ hδ] with J hJ h
  intro t ht
  have ht' := Icc_subset_Ico_right hT.2 ht
  have hf := (hg.integrable_cutoffFlux ht' p hJ).abs
  have h' := h t ht
  rw [dist_zero_left, Real.norm_eq_abs, integral_prod _ hf] at h'
  rw [dist_zero_left]
  refine (norm_integral_le_of_norm_le hf.integral_prod_left
    (.of_forall fun x => ?_)).trans_lt ((le_abs_self _).trans_lt h')
  rw [Real.norm_eq_abs, abs_abs, ← hg.integral_cutoffFlux_velocity ht', ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun v => cutoffFlux (physical ε g) p J t (x,v))

/-- Vanishing of the boundary error integrated over the time interval. -/
theorem cutoffFlux_time_tendsto (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) :
    Tendsto (fun J => ∫ r in Ioc (0:ℝ) t,
      ∫ z, cutoffFlux (physical ε g) p J r z ∂volume.prod volume) atTop (𝓝 0) := by
  let H := fun J r => ∫ z, cutoffFlux (physical ε g) p J r z ∂volume.prod volume
  have hl := hg.cutoffFlux_tendsto ht p
  have hm : ∀ᶠ J in atTop, AEStronglyMeasurable (H J) (volume.restrict (Ioc (0:ℝ) t)) := by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    exact ((hg.continuousOn_cutoffFlux ht p hJ).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hb : ∀ᶠ J in atTop, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) t), ‖H J r‖ ≤ 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl 1 zero_lt_one] with J hJ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simpa only [dist_zero_left] using (hJ r (Ioc_subset_Icc_self hr)).le
  have hc : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) t),
      Tendsto (fun J => H J r) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hl.tendsto_at (Ioc_subset_Icc_self hr)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := H) (f := fun _ => (0:ℝ)) (fun _ => 1) hm hb
    (integrableOn_const measure_Ioc_lt_top.ne) hc

/-- The global invariant equality deduced directly from local moment laws
and the disappearing boundary flux. -/
theorem conserves_from_local (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) :
    Conserves ε (fun z => physical ε g t z.1 z.2) p.test := by
  have hi (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) :
      Integrable (fun z : Phase => p.test z.2 * physical ε g r z.1 z.2) (volume.prod volume) :=
    (measurePreserving_flight_shear (1 - r)).integrable_comp_of_integrable
      (hg.integrable_tested hr p)
  have h := (cutoffMoment_limit (f := physical ε g) (p := p) (hi t ht)).sub
    (cutoffMoment_limit (f := physical ε g) (p := p) (hi 0 ⟨le_rfl,zero_lt_one⟩))
  have he := tendsto_nhds_unique_of_eventuallyEq h (hg.cutoffFlux_time_tendsto ht p)
    ((eventually_ge_atTop 1).mono fun _ hJ => hg.cutoffMoment_sub_initial ht p hJ)
  refine ⟨hi t ht, ?_⟩
  simpa only [hg.datum_eq] using sub_eq_zero.mp he

end Controlled
end Landau
