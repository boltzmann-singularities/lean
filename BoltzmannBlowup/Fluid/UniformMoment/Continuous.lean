module

public import BoltzmannBlowup.Fluid.UniformMoment.Basic
public import BoltzmannBlowup.Fluid.Classical.Joint

/-!
# Continuity of the absolute derivative density

We use domination on each bounded subregion before the focus to prove
joint continuity of the derivative density in Section 5. Its spatial
supremum in the proof of `eq:control` is then lower semicontinuous as a
function of time on the pre-focusing interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T : ℝ} {F : Gas}

/-- Derivative of a regular gas in a spatial direction, jointly in time,
position and velocity. -/
theorem dx_joint (h : Classical.Regularity ε T F) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × Phase => Pulse.dx F i p.1 p.2.1 p.2.2)
      (Ico 0 T ×ˢ univ) := by
  have h' : Classical.PhaseRegular ε T F := ⟨h.phase, h.continuous, h.bound⟩
  refine (h'.continuous_fderiv.clm_apply
    (g := fun _ => (axis i,(0 : Vel))) continuousOn_const).congr ?_
  exact fun p hp => dx_phase (h.phase p.1 hp.1) i p.2.1 p.2.2

private theorem dx_local (h : Classical.Regularity ε T F) (i : Fin 3)
    {S : ℝ} (hS : S ∈ Ico 0 T) (R : ℝ) :
    ContinuousOn (Function.uncurry (derivativeMass F i))
      (Icc 0 S ×ˢ Metric.closedBall (0 : Vel) R) := by
  obtain ⟨b,hb,hu⟩ := h.moments 1 S hS R
  have ht (s : ℝ) (hs : s ∈ Icc 0 S) : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt hS.2⟩
  refine continuousOn_of_dominated
    (F := fun p : ℝ × Vel => fun v => |Pulse.dx F i p.1 p.2 v|)
    (fun p hp => ?_) (fun p hp => ae_of_all _ fun v => ?_) hb
    (ae_of_all _ fun v => ?_)
  · exact (slice_meas (dx_continuous (h.phase _ (ht _ hp.1)) i).measurable
      p.2).norm.aestronglyMeasurable
  · have he := hu p.1 hp.1 p.2 v (by simpa using hp.2)
    refine le_trans ?_ ((le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (bracket_one v))).trans he)
    rw [Real.norm_eq_abs, abs_abs, dx_phase (h.phase _ (ht _ hp.1)), Classical.jet,
      norm_iteratedFDeriv_one]
    simpa [Prod.norm_def,axis] using
      (fderiv ℝ (Function.uncurry (F p.1)) (p.2,v)).le_opNorm (axis i,0)
  · refine ContinuousOn.abs ((dx_joint h i).comp
      (show Continuous (fun p : ℝ × Vel => (p.1,p.2,v)) by fun_prop).continuousOn
      (fun _ hp => ⟨ht _ hp.1,mem_univ _⟩))

/-- The velocity integral of the absolute derivative is jointly continuous
in time and position before the focus, including the initial slice. -/
theorem continuous_mass (h : Classical.Regularity ε T F) (i : Fin 3) :
    ContinuousOn (Function.uncurry (derivativeMass F i)) (Ico 0 T ×ˢ univ) := by
  intro p hp
  obtain ⟨S,ht,hS⟩ := exists_between hp.1.2
  have hx : ‖p.2‖ < ‖p.2‖ + 1 := lt_add_one _
  have hc := dx_local h i (show S ∈ Ico 0 T from ⟨hp.1.1.trans ht.le,hS⟩) (‖p.2‖+1)
  refine (hc p ⟨⟨hp.1.1,ht.le⟩,by simp⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ht),
    ((continuous_snd.norm.tendsto p).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hx)] with q hq hq' hx'
  exact ⟨⟨hq.1.1,hq'.le⟩,by simpa using hx'.le⟩

/-- Measurability of the supremum on the whole time axis under a
slice-wise boundedness hypothesis. -/
theorem measurable_supremum (h : Classical.Regularity ε T F) (i : Fin 3)
    (hb : ∀ t ∈ Ico 0 T, BddAbove (range (derivativeMass F i t))) :
    Measurable (supremum T F i) := by
  have hc (x : Vel) : ContinuousOn (fun t => derivativeMass F i t x) (Ico 0 T) :=
    (continuous_mass h i).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,mem_univ _⟩)
  have hl := lowerSemicontinuous_ciSup
    (f := fun (x : Vel) (t : Ico 0 T) => derivativeMass F i t x)
    (fun t => hb t t.property) (fun x => (hc x).domRestrict.lowerSemicontinuous)
  refine measurable_of_restrict_of_restrict_compl (measurableSet_Ico (a := 0) (b := T)) ?_ ?_
  · have he : (Ico 0 T).domRestrict (supremum T F i) =
        fun t : Ico 0 T => ⨆ x, derivativeMass F i t x := by
      funext t
      rw [domRestrict_apply, supremum, indicator_of_mem t.property]
    rw [he]
    exact hl.measurable
  · have he : (Ico 0 T)ᶜ.domRestrict (supremum T F i) = fun _ => 0 := by
      funext t
      rw [domRestrict_apply, supremum, indicator_of_notMem t.property]
    rw [he]
    exact measurable_const

end BoltzmannBlowup.Fluid.UniformMoment
