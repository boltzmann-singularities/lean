module

public import BoltzmannBlowup.Fluid.LerayAveraging.Temporal

/-!
# Integration over the momentum time triangle

For the time-dependent momentum equation in Remark 4 of
`sec:conclude`, integrate the static law at time t against the
time derivative of the probe at t. Reversing the order of the two
time variables leaves a test at the upper endpoint minus the test
evaluated at the time of the momentum flux.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Averaging LerayAveraging

variable {A φ : ST → ℝ} {U : ℝ}

private theorem temporal_triangle (hA : Integrable A (slab U))
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Integrable (fun t => ∫ z, A z * testT φ (t,z.2) ∂slab t) (Averaging.times U) ∧
      (∫ t, (∫ z, A z * testT φ (t,z.2) ∂slab t) ∂Averaging.times U) =
        (∫ z, A z * φ (U,z.2) ∂slab U) - ∫ z, A z * φ z ∂slab U := by
  let S := {p : ℝ × ST | p.2.1 ≤ p.1}
  let g (p : ℝ × ST) := A p.2 * testT φ (p.1,p.2.2)
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst
  have hc := (testT_smooth hφ).continuous
  obtain ⟨_,hb⟩ := (testT_compact hs).exists_bound_of_continuous hc
  have hg : Integrable g ((Averaging.times U).prod (slab U)) :=
    (hA.comp_snd _).mul_bdd
      (hc.comp (show Continuous (fun p : ℝ × ST => (p.1,p.2.2)) by fun_prop)).aestronglyMeasurable
      (.of_forall fun _ => hb _)
  have hi := hg.indicator hS
  have he : (fun t => ∫ z, S.indicator g (t,z) ∂slab U) =ᵐ[Averaging.times U]
      fun t => ∫ z, A z * testT φ (t,z.2) ∂slab t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : (fun z => S.indicator g (t,z)) =
        (Iic t ×ˢ univ).indicator (fun z => A z * testT φ (t,z.2)) := by
      ext z
      simp [indicator, S, g]
    have hi' : Iic t ∩ Icc 0 U = Icc 0 t := by
      ext r
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
    rw [heq,integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    unfold slab
    rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict measurableSet_Iic,hi']
  have he' : (fun z => ∫ t, S.indicator g (t,z) ∂Averaging.times U) =ᵐ[slab U]
      fun z => A z * φ (U,z.2) - A z * φ z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with z hz
    have heq : (fun t => S.indicator g (t,z)) =
        (Ici z.1).indicator (fun t => A z * testT φ (t,z.2)) := by
      ext t
      simp [indicator, S, g]
    have hi' : Ici z.1 ∩ Icc 0 U = Icc z.1 U := by
      ext r
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hz.1.trans h.1,h.2⟩⟩
    rw [heq,integral_indicator measurableSet_Ici]
    unfold Averaging.times
    rw [Measure.restrict_restrict measurableSet_Ici,hi',integral_const_mul,
      integral_testT hφ _ hz.2, mul_sub]
  obtain ⟨_,hb'⟩ := hs.exists_bound_of_continuous hφ.continuous
  have h₁ : Integrable (fun z => A z * φ (U,z.2)) (slab U) :=
    hA.mul_bdd (hφ.continuous.comp
      (show Continuous (fun z : ST => (U,z.2)) by fun_prop)).aestronglyMeasurable
        (.of_forall fun _ => hb' _)
  have h₂ : Integrable (fun z => A z * φ z) (slab U) :=
    hA.mul_bdd hφ.continuous.aestronglyMeasurable (.of_forall hb')
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_prod _ hi,integral_prod_symm _ hi,
    integral_congr_ae he',integral_sub h₁ h₂]

/-- The triangular identity only needs flux integrability on bounded spatial boxes.
Cut off outside the spatial projection of a compact support. -/
theorem flux_triangle (hA : ∀ R, Integrable A (box U R))
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Integrable (fun t => ∫ z, A z * testT φ (t,z.2) ∂slab t) (Averaging.times U) ∧
      (∫ t, (∫ z, A z * testT φ (t,z.2) ∂slab t) ∂Averaging.times U) =
        (∫ z, A z * φ (U,z.2) ∂slab U) - ∫ z, A z * φ z ∂slab U := by
  obtain ⟨R,hR⟩ := (hs.isCompact.image continuous_snd).isBounded.subset_closedBall (0:Vel)
  let K := (univ : Set ℝ) ×ˢ Metric.closedBall (0 : Vel) R
  have hi : Integrable (K.indicator A) (slab U) := by
    rw [integrable_indicator_iff (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)]
    unfold IntegrableOn slab
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact hA R
  have he (z : ST) (t : ℝ) :
      K.indicator A z * φ (t,z.2) = A z * φ (t,z.2) ∧
      K.indicator A z * testT φ (t,z.2) = A z * testT φ (t,z.2) := by
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz, and_self]
    have h : (t,z.2) ∉ tsupport φ := fun h' => hz ⟨trivial,hR ⟨(t,z.2),h',rfl⟩⟩
    simp [image_eq_zero_of_notMem_tsupport h, testT, fderiv_of_notMem_tsupport ℝ h]
  have hh := temporal_triangle hi hφ hs
  simp_rw [fun z t => (he z t).2, fun z t => (he z t).1] at hh
  exact hh

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
