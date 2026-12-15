module

public import BoltzmannBlowup.Fluid.Mild.Transport
public import BoltzmannBlowup.Fluid.Renormalized.Basic

/-!
# Continuity in the local phase norm

The continuity assertion of Remark 4 (`sec:conclude`) follows from
uniform approximation on each compact cylinder in the phase L¹
norm. We give the argument independently of the equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

/-- The local phase distance on a fixed compact set. -/
def gap (K : Set Phase) (f g : Vel → Vel → ℝ) :=
  ∫ z in K, |f z.1 z.2 - g z.1 z.2| ∂volume.prod volume

/-- Symmetry of the phase distance. -/
theorem gap_comm (K : Set Phase) (f g : Vel → Vel → ℝ) :
    gap K f g = gap K g f := by
  exact integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm ..)

/-- Triangle inequality in the local phase norm. -/
theorem gap_triangle {K : Set Phase} {f g w : Vel → Vel → ℝ}
    (hf : IntegrableOn (Function.uncurry f) K (volume.prod volume))
    (hg : IntegrableOn (Function.uncurry g) K (volume.prod volume))
    (hw : IntegrableOn (Function.uncurry w) K (volume.prod volume)) :
    gap K f w ≤ gap K f g + gap K g w := by
  have h₁ := (hf.sub hg).abs
  have h₂ := (hg.sub hw).abs
  refine (integral_mono (hf.sub hw).abs (h₁.add h₂)
    (fun z => abs_sub_le (f z.1 z.2) (g z.1 z.2) (w z.1 z.2))).trans_eq ?_
  exact integral_add' h₁ h₂

variable {U t : ℝ} {F : ℕ → Gas} {G : Gas}

/-- Joint continuity gives local norm continuity, also at endpoints. -/
theorem joint_local (h : Mild.Joint (Icc 0 U) G) : Renormalized.Local 0 U G := by
  refine ⟨fun _ ht _ hK => (h.phase ht).continuousOn.integrableOn_compact hK,?_⟩
  intro t ht K hK
  let : IsFiniteMeasure ((volume.prod volume).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hb : ContinuousOn (fun z : ℝ × Phase => G z.1 z.2.1 z.2.2) (Icc 0 U ×ˢ K) :=
    ContinuousOn.mono h fun _ hz => ⟨hz.1,trivial⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hb
  have he : (∫ _ : Phase in K, (0:ℝ) ∂volume.prod volume) = 0 := integral_zero ..
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C+C,?_⟩ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((h.phase hs).sub (h.phase ht)).abs.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le ..).trans (add_le_add (hC (s,z) ⟨hs,hz⟩) (hC (t,z) ⟨ht,hz⟩))
  · refine ae_of_all _ fun z => ?_
    have hc : ContinuousOn (fun s => G s z.1 z.2) (Icc 0 U) :=
      ContinuousOn.comp h (f := fun s => (s,z)) (by fun_prop)
        (fun _ hs => ⟨hs,trivial⟩)
    simpa only [sub_self,abs_zero] using
      ((hc t ht).tendsto.sub (tendsto_const_nhds (x := G t z.1 z.2))).abs

/-- Uniform local approximation on the slab transfers continuity in
the phase norm from the approximants to their limit. -/
theorem local_of_uniform (hf : ∀ i, Renormalized.Local 0 U (F i))
    (hg : ∀ t ∈ Icc 0 U, ∀ K : Set Phase, IsCompact K →
      IntegrableOn (Function.uncurry (G t)) K (volume.prod volume))
    (h : ∀ K : Set Phase, IsCompact K → ∀ η > 0, ∀ᶠ i in atTop, ∀ t ∈ Icc 0 U,
      gap K (F i t) (G t) ≤ η) : Renormalized.Local 0 U G := by
  refine ⟨hg,?_⟩
  intro t ht K hK
  change Tendsto (fun s => gap K (G s) (G t)) (𝓝[Icc 0 U] t) (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hp : 0 < δ/3 := by positivity
  obtain ⟨i,hi⟩ := (h K hK _ hp).exists
  have hc : Tendsto (fun s => gap K (F i s) (F i t)) (𝓝[Icc 0 U] t) (𝓝 0) :=
    (hf i).continuous t ht K hK
  filter_upwards [self_mem_nhdsWithin,hc.eventually (gt_mem_nhds hp)] with s hs he
  have h₁ := (hf i).integrable s hs K hK
  have h₂ := (hf i).integrable t ht K hK
  have hn : 0 ≤ gap K (G s) (G t) := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  refine (gap_triangle (hg s hs K hK) h₁ (hg t ht K hK)).trans_lt ?_
  rw [gap_comm K (G s)]
  have ha := gap_triangle h₁ h₂ (hg t ht K hK)
  have hb : gap K (F i s) (F i t) < δ/3 := he
  linarith only [hi s hs,hi t ht,ha,hb]

end LogLimit
end BoltzmannBlowup.Fluid.Global
