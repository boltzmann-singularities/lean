module

public import Landau.Conservation.LocalIntegration

/-!
# Time evolution of a spatially truncated moment

Section 4.1 of Theorem 1 (`theo:main`). Integrating the local law in
space gives the precise boundary flux at each time. Integrating once
more in time identifies the accumulated error on a truncated domain.
Only a compact pre-focusing slab is used.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace Landau.Controlled

open Conservation

variable {ε T t J : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

private theorem truncated_bounds (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 0 < J) :
    ∃ A : ℝ, ∀ t ∈ Icc (0:ℝ) T, ∀ x : Vel,
      ‖spatialCutoff J x * localMoment (physical ε g) p t x‖ ≤ spatialCutoff J x * A ∧
      ‖spatialCutoff J x * localDivergence (physical ε g) p t x‖ ≤ spatialCutoff J x * A := by
  obtain ⟨A, _, hA⟩ := hg.local_control hT (show 0 ≤ 2 * J by positivity)
  refine ⟨∫ v, A * Phi v, fun t ht x => ⟨spatialCutoff_mul_le hJ fun hx => ?_,
    spatialCutoff_mul_le hJ fun hx => ?_⟩⟩
  · exact norm_integral_le_of_norm_le (integrable_Phi.const_mul A)
      (.of_forall fun v => (hA t ht x hx v).moment p)
  · rw [hg.localDivergence_eq (Icc_subset_Ico_right hT.2 ht)]
    exact norm_integral_le_of_norm_le (integrable_Phi.const_mul A)
      (.of_forall fun v => (hA t ht x hx v).transport p)

/-- Time continuity of the truncated moment, including both endpoints. -/
theorem continuousOn_cutoffMoment (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 0 < J) :
    ContinuousOn (cutoffMoment (physical ε g) p J) (Icc (0:ℝ) T) := by
  obtain ⟨A, hA⟩ := hg.truncated_bounds hT p hJ
  unfold cutoffMoment
  exact continuousOn_of_dominated
    (fun _ ht => (hg.integrable_cutoffMoment (Icc_subset_Ico_right hT.2 ht) p
      hJ).aestronglyMeasurable)
    (fun t ht => .of_forall fun x => (hA t ht x).1) ((integrable_spatialCutoff hJ).mul_const A)
    (.of_forall fun x => continuousOn_const.mul (hg.continuousOn_localMoment hT p x))

/-- Time continuity of the cut-off flux integral follows from the local
divergence formula and compact spatial support. -/
theorem continuousOn_cutoffFlux (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    ContinuousOn (fun r => ∫ z, cutoffFlux (physical ε g) p J r z ∂volume.prod volume)
      (Icc (0:ℝ) T) := by
  have hJ' := zero_lt_one.trans_le hJ
  obtain ⟨A, hA⟩ := hg.truncated_bounds hT p hJ'
  have h : ContinuousOn (fun r =>
      ∫ x, spatialCutoff J x * localDivergence (physical ε g) p r x) (Icc (0:ℝ) T) :=
    continuousOn_of_dominated
      (fun _ ht => (hg.integrable_cutoffDivergence (Icc_subset_Ico_right hT.2 ht) p
        hJ').aestronglyMeasurable)
      (fun t ht => .of_forall fun x => (hA t ht x).2) ((integrable_spatialCutoff hJ').mul_const A)
      (.of_forall fun x => continuousOn_const.mul (hg.continuousOn_localDivergence hT p x))
  refine h.neg.congr fun r hr => ?_
  rw [Pi.neg_apply, hg.integral_cutoffDivergence (Icc_subset_Ico_right hT.2 hr) p hJ, neg_neg]

/-- The derivative of the truncated moment is exactly the transport error
from the spatial cut-off. -/
theorem cutoffMoment_deriv (ht : t ∈ Ioo (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    HasDerivAt (cutoffMoment (physical ε g) p J)
      (∫ z, cutoffFlux (physical ε g) p J t z ∂volume.prod volume) t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have hJ' := zero_lt_one.trans_le hJ
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨A, hA⟩ := hg.truncated_bounds ⟨ht.1.le.trans htT.le,hT⟩ p hJ'
  let F := fun r x => spatialCutoff J x * localMoment (physical ε g) p r x
  let G := fun r x => -(spatialCutoff J x * localDivergence (physical ε g) p r x)
  have hn : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 htT
  have hm : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) volume := by
    filter_upwards [Ico_mem_nhds ht.1 ht.2] with r hr
    exact (hg.integrable_cutoffMoment hr p hJ').aestronglyMeasurable
  have hd (x : Vel) (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (fun s => F s x) (G r x) r := by
    simpa only [F, G, mul_neg] using
      (hg.hasDerivAt_localMoment ⟨hr.1,hr.2.trans hT⟩ p x).const_mul (spatialCutoff J x)
  have hb (x : Vel) (r : ℝ) (hr : r ∈ Ioo 0 T) : ‖G r x‖ ≤ spatialCutoff J x * A := by
    unfold G
    rw [norm_neg]
    exact (hA r (Ioo_subset_Icc_self hr) x).2
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hn hm
    (hg.integrable_cutoffMoment ht' p hJ')
    (hg.integrable_cutoffDivergence ht' p hJ').neg.aestronglyMeasurable
    (.of_forall hb) ((integrable_spatialCutoff hJ').mul_const A) (.of_forall hd)).2
  unfold G at h
  rw [integral_neg, hg.integral_cutoffDivergence ht' p hJ, neg_neg] at h
  exact h

/-- Time-integrated local conservation law with the exact boundary term. -/
theorem cutoffMoment_sub_initial (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    cutoffMoment (physical ε g) p J t - cutoffMoment (physical ε g) p J 0 =
      ∫ r in Ioc (0:ℝ) t, ∫ z, cutoffFlux (physical ε g) p J r z ∂volume.prod volume := by
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :=
    hg.cutoffMoment_deriv (show r ∈ Ioo (0:ℝ) 1 from ⟨hr.1, hr.2.trans ht.2⟩) p hJ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hg.continuousOn_cutoffMoment ht p (zero_lt_one.trans_le hJ)) hd
    ((hg.continuousOn_cutoffFlux ht p hJ).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_of_le ht.1] at h
  exact h.symm

/-- Pointwise time differentiation of the truncated moment, written with
the local flux vector and including the right derivative at zero. -/
theorem cutoffMoment_derivWithin (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    HasDerivWithinAt (cutoffMoment (physical ε g) p J)
      (∫ x, boundaryFlux (physical ε g) p J t x) (Ico 0 1) t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  have hT' : T ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans htT.le, hT⟩
  have hn : Icc 0 T ∈ 𝓝[Ico 0 1] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)] with r hr hr'
    exact ⟨hr.1, le_of_lt hr'⟩
  rw [← hg.integral_cutoffFlux ht p hJ]
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin
    (Linear.hasDerivWithinAt_of_integral (hg.continuousOn_cutoffFlux hT' p hJ)
      (fun s hs => ?_) ⟨ht.1,htT.le⟩) hn
  rw [← hg.cutoffMoment_sub_initial (Icc_subset_Ico_right hT hs) p hJ, add_sub_cancel]

end Landau.Controlled
