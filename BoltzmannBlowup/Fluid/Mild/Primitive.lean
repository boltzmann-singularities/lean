module

public import BoltzmannBlowup.Fluid.Mild.Basic
public import BoltzmannBlowup.Fluid.Gain.Time
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic integrals through a single exceptional time

Section 5, `sec:perturbation`. The integrands need only be continuous
away from the focus and dominated by an integrable function. The main
lemmas `continuousOn_primitive`, `primitive_deriv`, `recover_integral`
apply also when the terminal time is beyond the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Mild

/-- The regular times on a slab extending up to U. -/
def regularTimes (T U : ℝ) := {s | s ∈ Icc 0 U ∧ s ≠ T}

/-- Removing the single exceptional time does not change the restricted measure. -/
theorem restrict_regularTimes (T U : ℝ) :
    volume.restrict (regularTimes T U) = volume.restrict (Icc 0 U) := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [volume.ae_ne T] with s hs
  exact and_iff_left hs

/-- Almost every time is regular. -/
theorem ae_regularTimes (T U : ℝ) : ∀ᵐ s ∂volume.restrict (Icc 0 U), s ∈ regularTimes T U := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne T)]
    with s hs hn
  exact ⟨hs, hn⟩

/-- A function continuous at all regular times is measurable on the slab. -/
theorem measurable_regular {T U : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (regularTimes T U)) :
    AEStronglyMeasurable f (volume.restrict (Icc 0 U)) := by
  rw [← restrict_regularTimes T U]
  exact hf.aestronglyMeasurable (measurableSet_Icc.inter (measurableSet_singleton T).compl)

/-- Integrability follows from an almost everywhere continuous representative
bounded by an integrable majorant. -/
theorem integrable_regular {T U : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (regularTimes T U))
    (hg : IntegrableOn g (Icc 0 U)) (hb : ∀ s ∈ regularTimes T U, |f s| ≤ g s) :
    IntegrableOn f (Icc 0 U) := by
  refine hg.mono' (measurable_regular hf) ?_
  filter_upwards [ae_regularTimes T U] with s hs
  rw [Real.norm_eq_abs]
  exact hb s hs

/-- A moving upper endpoint and continuously varying parameters can be
passed through the time integral even at the focusing time. -/
theorem continuousOn_primitive {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {T U : ℝ} {τ : X → ℝ} {f : X → ℝ → ℝ} {g : ℝ → ℝ}
    (ht : ContinuousOn τ S) (hm : MapsTo τ S (Icc 0 U))
    (hf : ContinuousOn (Function.uncurry f) (S ×ˢ regularTimes T U))
    (hg : IntegrableOn g (Icc 0 U))
    (hb : ∀ p ∈ S, ∀ s ∈ regularTimes T U, |f p s| ≤ g s) :
    ContinuousOn (fun p => ∫ s in Icc 0 (τ p), f p s) S := by
  let F := fun p => (Iic (τ p)).indicator (f p)
  have he (p : X) (hp : p ∈ S) :
      (∫ s in Icc 0 (τ p), f p s) = ∫ s in Icc 0 U, F p s := by
    unfold F
    have hs : Icc 0 (τ p) = Icc 0 U ∩ Iic (τ p) := by
      ext s
      simp only [mem_Icc, mem_inter_iff, mem_Iic]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans (hm hp).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iic, hs]
  refine ContinuousOn.congr ?_ he
  intro p hp
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := F p) g ?_ ?_ hg ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hc : ContinuousOn (f q) (regularTimes T U) :=
      hf.comp (f := fun s => (q,s)) (by fun_prop) (fun _ hs => ⟨hq,hs⟩)
    exact (measurable_regular hc).indicator measurableSet_Iic
  · filter_upwards [self_mem_nhdsWithin] with q hq
    filter_upwards [ae_regularTimes T U] with s hs
    rw [Real.norm_eq_abs]
    by_cases h : s ∈ Iic (τ q)
    · simpa only [F, indicator_of_mem h] using hb q hq s hs
    · simp only [F, indicator_of_notMem h, abs_zero]
      exact (abs_nonneg _).trans (hb q hq s hs)
  · filter_upwards [ae_regularTimes T U, ae_restrict_of_ae (volume.ae_ne (τ p))] with s hs hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hc : ContinuousOn (fun q => f q s) S :=
        hf.comp (f := fun q => (q,s)) (by fun_prop) (fun _ hq => ⟨hq,hs⟩)
      simp only [F, indicator_of_mem (show s ∈ Iic (τ p) from h.le)]
      refine (hc p hp).tendsto.congr' ?_
      filter_upwards [(ht p hp).tendsto.eventually_const_lt h] with q hq
      exact (indicator_of_mem (show s ∈ Iic (τ q) from hq.le) (f q)).symm
    · simp only [F, indicator_of_notMem (show s ∉ Iic (τ p) from h.not_ge)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(ht p hp).tendsto.eventually_lt_const h] with q hq
      exact (indicator_of_notMem (show s ∉ Iic (τ q) from hq.not_ge) (f q)).symm

/-- Differentiate a primitive from within the slab at each regular time. -/
theorem primitive_deriv {T U t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (regularTimes T U)) (hi : IntegrableOn f (Icc 0 U))
    (ht : t ∈ regularTimes T U) :
    HasDerivWithinAt (fun u => ∫ s in Icc 0 u, f s) (f t) (Icc 0 U) t := by
  let _ : Fact (t ∈ Icc 0 U) := ⟨ht.1⟩
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.1).mpr
    (hi.mono_set (Icc_subset_Icc le_rfl ht.1.2))
  have h₂ : ContinuousWithinAt f (Icc 0 U) t :=
    (hf t ht).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds ht.2)))
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 U)
    h₁ ⟨Icc 0 U, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩ h₂
  have he (u : ℝ) (hu : u ∈ Icc 0 U) :
      (∫ s in Icc 0 u, f s) = ∫ s in (0 : ℝ)..u, f s := by
    rw [intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  exact hd.congr he (he t ht.1)

private theorem recover_segment {T U a b : ℝ} {F g : ℝ → ℝ} (hab : a ≤ b)
    (hs : Icc a b ⊆ Icc 0 U) (he : ∀ t ∈ Ioo a b, t ≠ T)
    (hc : ContinuousOn F (Icc 0 U)) (hi : IntegrableOn g (Icc 0 U))
    (hd : ∀ t ∈ regularTimes T U, HasDerivWithinAt F (g t) (Icc 0 U) t) :
    (∫ s in a..b, g s) = F b - F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mono hs) ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hi.mono_set hs))
  intro t ht
  exact (hd t ⟨hs (Ioo_subset_Icc_self ht), he t ht⟩).hasDerivAt
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hs)

/-- Recover an integral equation on a closed slab by applying the
fundamental theorem separately on the two sides of the exceptional time. -/
theorem recover_integral {T U : ℝ} {F g : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn F (Icc 0 U)) (hi : IntegrableOn g (Icc 0 U))
    (hd : ∀ t ∈ regularTimes T U, HasDerivWithinAt F (g t) (Icc 0 U) t)
    (t : ℝ) (ht : t ∈ Icc 0 U) : F t = F 0 + ∫ s in Icc 0 t, g s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  rcases le_total t T with h | h
  · rw [recover_segment ht.1 (Icc_subset_Icc le_rfl ht.2)
      (fun _ hu => (hu.2.trans_le h).ne) hc hi hd]
    ring
  · have h₁ := Icc_subset_Icc (le_refl (0 : ℝ)) (h.trans ht.2)
    have h₂ := Icc_subset_Icc hT ht.2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hi.mono_set h₁))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (hi.mono_set h₂)),
      recover_segment hT h₁ (fun _ hu => hu.2.ne) hc hi hd,
      recover_segment h h₂ (fun _ hu => hu.1.ne') hc hi hd]
    ring

end BoltzmannBlowup.Fluid.Mild
