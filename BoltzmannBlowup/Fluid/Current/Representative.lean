module

public import BoltzmannBlowup.Fluid.Current.TraceEnergy

/-!
# The weakly continuous Leray representative

The conclusion of Remark 4 in `sec:conclude` holds for the trajectory
itself, with pointwise agreement on the whole classical time interval,
a unique spatial L² trace at the terminal time and the global energy
inequality at every time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Trace

variable {u f w w' : Field} {T : ℝ} {G : MatrixField}

/-- Strong convergence of the representative to its prescribed datum at time zero. -/
theorem Trace.strong_initial (hT : 0 < T) (hf : NS T f) (he : EqOn w f (Ico 0 T)) :
    Tendsto (fun t => (eLpNorm (w t - f 0) 2 volume).toReal) (𝓝[≥] 0) (𝓝 0) := by
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have ht : ContinuousWithinAt (classOf ∘ f) (Ici 0) (0:ℝ) :=
    (classical_strong hf 0 h₀).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)
  apply (tendsto_iff_norm_sub_tendsto_zero.mp ht).congr'
  filter_upwards [Ico_mem_nhdsGE hT] with t ht
  have hh : ⇑(classOf (f t) - classOf (f 0)) =ᵐ[volume] f t - f 0 :=
    (Lp.coeFn_sub _ _).trans ((class_eq (classical_mem hf ht)).sub
      (class_eq (classical_mem hf h₀)))
  rw [he ht,Function.comp_apply,Function.comp_apply,Lp.norm_def,eLpNorm_congr_ae hh]

/-- The velocity limit admits a measurable, weakly continuous realization. It agrees
pointwise with the entire given trajectory before the terminal time, and satisfies the
integrated equations and energy inequality at every time, including the terminal time. -/
theorem WeakFlow.representative (h : WeakFlow u G (f 0)) (hT : 0 < T) (hf : NS T f)
    (ha : ∀ᵐ t ∂volume.restrict (Ico 0 T), u t =ᵐ[volume] f t) :
    ∃ w, LerayRepresentative u w G f T := by
  obtain ⟨w,p,he⟩ := Trace.path h hf ha
  exact ⟨w,p.slice,fun _ ht => he ht,Trace.strong_initial hT hf he,fun _ hb => p.continuous hb,
    p.energy h,p.flow h,p.divergence_zero h,p.momentum h⟩

/-- In particular the weak left trace of the classical trajectory at the terminal time
always exists in L² and is the value chosen for the continuation. -/
theorem LerayRepresentative.terminal_trace (h : LerayRepresentative u w G f T)
    (hT : 0 < T) {φ : Vel → Vel} (hφ : MemLp φ 2 volume) :
    Tendsto (fun t => ∫ x, ⟪f t x,φ x⟫) (𝓝[<] T) (𝓝 (∫ x, ⟪w T x,φ x⟫)) := by
  have ht := (h.weak _ hφ T hT.le).continuousAt (Ici_mem_nhds hT)
  refine ht.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  rw [h.agreement _ ht]

/-- Any two such choices for the same weak limit agree as L² classes at every time.
This concerns time traces and does not assume uniqueness of weak Navier–Stokes flows. -/
theorem LerayRepresentative.unique (h : LerayRepresentative u w G f T)
    (h' : LerayRepresentative u w' G f T) (t : ℝ) (ht : 0 ≤ t) :
    w t =ᵐ[volume] w' t := by
  have hv := (h.energy t ht).1
  have hv' := (h'.energy t ht).1
  have he : classOf (w t) = classOf (w' t) := by
    apply ext_inner_right ℝ
    intro y
    rw [← class_self y,inner_class hv (Lp.memLp y),inner_class hv' (Lp.memLp y)]
    refine Trace.unique (h.weak _ (Lp.memLp y)) (h'.weak _ (Lp.memLp y)) ?_ ht
    filter_upwards [h.slice,h'.slice] with s hs hs'
    apply integral_congr_ae
    filter_upwards [hs,hs'] with x hx hx'
    rw [hx,hx']
  exact (class_eq hv).symm.trans (he.symm ▸ class_eq hv')

end BoltzmannBlowup.Fluid.LerayEntropy
