module

public import BoltzmannBlowup.Fluid.Current.TraceLaw
public import BoltzmannBlowup.Fluid.Space.Tails

/-!
# Exact preterminal agreement for the weak trace

On a compact interval before the terminal time in Remark 4 of
`sec:conclude`, the classical trajectory is strongly continuous into
L². Equality with the limit on almost every time slice therefore
identifies the weak trace on **every** such slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

open Averaging LerayAveraging

variable {T S : ℝ} {u f : Field} {p : ℝ → Vel → ℝ} {v : ℝ → H}
  {G : MatrixField}

/-- Finite classical energy at each preterminal time. -/
theorem classical_mem (hf : NS T f) {t : ℝ} (ht : t ∈ Ico 0 T) :
    MemLp (f t) 2 volume := by
  obtain ⟨_,hS,_,h⟩ := hf.slab ht
  exact h.memLp_two ⟨ht.1,hS.1.le⟩

/-- Joint continuity of the classical field on the half-open interval. -/
theorem classical_on (hf : NS T f) :
    ContinuousOn (Function.uncurry f) (Ico 0 T ×ˢ univ) := by
  intro z hz
  obtain ⟨S,hS,_,h⟩ := hf.slab hz.1
  refine (h.continuous z ⟨⟨hz.1.1,hS.1.le⟩,trivial⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (gt_mem_nhds hS.1))] with y hy hs using ⟨⟨hy.1.1,le_of_lt hs⟩,trivial⟩

private theorem strong_on (hf : HydroSolution S f p) :
    ContinuousOn (classOf ∘ f) (Icc 0 S) := by
  intro t ht
  choose g hg hG using fun i => (hf.velocity i).envelope (ht.1.trans ht.2) []
  let b (x : Vel) := ∑ i, g i x
  have hb : MemLp b 2 volume := memLp_finsetSum _ fun i _ => hg i
  have hbound (r) (hr : r ∈ Icc 0 S) (x) : ‖f r x‖ ≤ b x := by
    exact (norm_le_axis_sum _).trans (Finset.sum_le_sum fun i _ => hG i r hr x)
  have hk : Tendsto (fun r => (eLpNorm (f r - f t) 2 volume).toReal)
      (𝓝[Icc 0 S] t) (𝓝 0) := by
    refine tendsto_real_eLpNorm_zero (by norm_num) (by norm_num) (hb.add hb) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((hf.memLp_two hr).sub (hf.memLp_two ht)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine ae_of_all _ fun x => ?_
      rw [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans ((add_le_add (hbound r hr x) (hbound t ht x)).trans
        (le_abs_self _))
    · refine ae_of_all _ fun x => ?_
      have hc : ContinuousOn (fun r => f r x) (Icc 0 S) :=
        hf.continuous.comp (f := fun r => (r,x)) (by fun_prop) fun _ h => ⟨h,trivial⟩
      simpa only [Pi.sub_apply,sub_self] using (hc t ht).tendsto.sub_const (f t x)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hk.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Lp.norm_def]
  have he : ⇑(classOf (f r) - classOf (f t)) =ᵐ[volume] f r - f t :=
    (Lp.coeFn_sub _ _).trans ((class_eq (hf.memLp_two hr)).sub (class_eq (hf.memLp_two ht)))
  rw [← eLpNorm_congr_ae he]
  rfl

/-- Strong continuity of the classical trajectory in spatial L² up to each
strictly preterminal time. -/
theorem classical_strong (hf : NS T f) :
    ContinuousOn (classOf ∘ f) (Ico 0 T) := by
  intro t ht
  obtain ⟨S,hS,_,h⟩ := hf.slab ht
  refine (strong_on h t ⟨ht.1,hS.1.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hS.1)]
    with r hr hs using ⟨hr.1,le_of_lt hs⟩

/-- Weak traces and the classical solution agree at each time in the common interval. -/
theorem classical_eq (hf : NS T f)
    (ha : ∀ᵐ t ∂volume.restrict (Ico 0 T), u t =ᵐ[volume] f t)
    (he : v =ᵐ[volume.restrict (Ici 0)] (classOf ∘ u))
    (hv : ∀ y, Continuous (fun t => ⟪v t,y⟫)) :
    EqOn v (classOf ∘ f) (Ico 0 T) := by
  have h' : v =ᵐ[volume.restrict (Ico 0 T)] (classOf ∘ f) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ico_subset_Ici_self he,
      ha,ae_restrict_mem measurableSet_Ico] with t ht hu ht'
    exact ht.trans (class_congr (classical_mem hf ht') hu)
  intro t ht
  apply ext_inner_right ℝ
  intro y
  refine Measure.eqOn_Ico_of_ae_eq volume ?_ (hv y).continuousOn
    ((classical_strong hf).inner (continuousOn_const (c := y))) ht
  filter_upwards [h'] with t ht
  rw [ht]

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
