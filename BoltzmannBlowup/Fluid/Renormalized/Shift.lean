module

public import BoltzmannBlowup.Fluid.Renormalized.Glue

/-!
# Restarting renormalised solutions at a later time

The continuation in Remark 4, `sec:conclude`, takes a solution
starting at time zero with the trace as its datum. `Global.shift`
translates it to the desired joining time and `restart` gives a
global solution preserving the earlier representative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε S U t : ℝ} {F G : Gas} {R W : ℝ → Phase → ℝ}

/-- Translate a solution in time. -/
def shift (S : ℝ) (F : Gas) : Gas := fun t => F (t-S)

/-- Translate a point of the shifted interval back to the old interval. -/
theorem shift_mem (ht : t ∈ Icc S U) : t-S ∈ Icc 0 (U-S) :=
  ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 S⟩

/-- The time change preserves the measure of each closed interval. -/
theorem shift_measure (S a b : ℝ) :
    MeasurePreserving (fun t : ℝ => t-S) (volume.restrict (Icc a b))
      (volume.restrict (Icc (a-S) (b-S))) := by
  have h := (measurePreserving_sub_right volume S).restrict_preimage
    (measurableSet_Icc (a := a-S) (b := b-S))
  rwa [preimage_sub_const_Icc,sub_add_cancel,sub_add_cancel] at h

/-- In particular the translation preserves the measure on the full slab. -/
theorem shift_slab (S U : ℝ) :
    MeasurePreserving (fun t : ℝ => t-S) (volume.restrict (Icc S U))
      (volume.restrict (Icc 0 (U-S))) := by
  simpa only [sub_self] using shift_measure S S U

/-- Substitution for the integrated rate on any interval. -/
theorem shift_integral (S a b : ℝ) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f (t-S)) = ∫ s in Icc (a-S) (b-S), f s :=
  (shift_measure S a b).integral_comp (Homeomorph.subRight S).measurableEmbedding f

/-- Translation of a weak balance leaves both boundary terms intact. -/
theorem Balance.shift (h : Balance 0 (U-S) R W) :
    Balance S U (fun t => R (t-S)) (fun t => W (t-S)) := by
  refine ⟨fun _ ht => h.boundary _ (shift_mem ht),
    ((shift_slab S U).prod (MeasurePreserving.id (volume.prod volume))).integrable_comp_of_integrable
      h.rate,fun a ha b hb hab => ?_⟩
  rw [shift_integral S a b (fun t => ∫ z, W t z ∂volume.prod volume)]
  exact h.identity _ (shift_mem ha) _ (shift_mem hb) (sub_le_sub_right hab S)

/-- Translate a test in the opposite direction. -/
theorem Test.shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : ℝ × X → ℝ} (h : Test φ) (S : ℝ) : Test (fun z => φ (z+(S,0))) :=
  ⟨h.1.comp (contDiff_id.add contDiff_const), h.2.comp_homeomorph (Homeomorph.addRight (S,0))⟩

/-- Translation of the kinetic equation. -/
theorem Kinetic.shift {Γ γ : ℝ → ℝ} {φ : ℝ × Phase → ℝ}
    (h : Kinetic ε 0 (U-S) Γ γ F (fun z => φ (z+(S,0)))) :
    Kinetic ε S U Γ γ (Renormalized.shift S F) φ := by
  refine (Balance.shift h).congr (fun t _ => ?_) (fun t _ => ?_)
  · simp only [normalized,Renormalized.shift,Prod.mk_add_mk,sub_add_cancel,add_zero]
  · simp only [normalized,source,transport,Renormalized.shift,fderiv_comp_add_right,
      Prod.mk_add_mk,sub_add_cancel,add_zero]

/-- Translation of the local mass equation. -/
theorem Mass.shift {ψ : ℝ × Vel → ℝ}
    (h : Mass ε 0 (U-S) F (fun z => ψ (z+(S,0)))) :
    Mass ε S U (Renormalized.shift S F) ψ := by
  refine (Balance.shift h).congr (fun t _ => ?_) (fun t _ => ?_)
  · simp only [Renormalized.shift,Prod.mk_add_mk,sub_add_cancel,add_zero]
  · simp only [drift,Renormalized.shift,fderiv_comp_add_right,Prod.mk_add_mk,sub_add_cancel,add_zero]

/-- Translation of norm continuity on compact phase sets. -/
theorem Local.shift (h : Local 0 (U-S) F) : Local S U (Renormalized.shift S F) := by
  refine ⟨fun _ ht => h.integrable _ (shift_mem ht),fun t ht K hK => ?_⟩
  have hc : ContinuousWithinAt (fun s : ℝ => s-S) (Icc S U) t := by fun_prop
  exact (h.continuous _ (shift_mem ht) K hK).comp
    (hc.tendsto_nhdsWithin (fun _ hs => shift_mem hs))

/-- Translation of the entropy inequality, including the finite-pair condition. -/
theorem Entropy.shift (h : Entropy ε 0 (U-S) F) :
    Entropy ε S U (Renormalized.shift S F) := by
  have hm := shift_slab S U
  refine ⟨fun _ ht => h.finite _ (shift_mem ht),
    hm.quasiMeasurePreserving.ae h.pairs, hm.quasiMeasurePreserving.ae h.production,
    hm.integrable_comp_of_integrable h.dissipation,fun t ht => ?_⟩
  have hs := shift_integral S S t (fun r => Moments.dissipation (F r))
  rw [sub_self] at hs
  unfold Renormalized.shift
  rw [hs,sub_self]
  exact h.inequality _ (shift_mem ht)

/-- Restart a global solution at time S, with no regularity of the
representative beyond that in the definition. -/
theorem Global.shift (h : Global ε 0 F) (S : ℝ) :
    Global ε S (Renormalized.shift S F) := by
  intro U hU
  have hf := h _ (sub_nonneg.mpr hU)
  refine ⟨hf.knudsen,hU,?_,fun _ ht => hf.nonnegative _ (shift_mem ht),hf.phase.shift,
    fun _ ht => hf.collision _ (shift_mem ht),?_,?_,?_,hf.entropy_law.shift⟩
  · obtain ⟨G,hm,he⟩ := hf.joint
    refine ⟨Renormalized.shift S G,?_,fun _ ht => he _ (shift_mem ht)⟩
    exact hm.comp (f := fun z : ℝ × Phase => (z.1-S,z.2)) (by fun_prop)
  · intro Γ γ hn K hK
    exact ((shift_slab S U).prod (MeasurePreserving.id ((volume.prod volume).restrict K)))
      |>.integrable_comp_of_integrable (hf.source_integrable Γ γ hn K hK)
  · exact fun Γ γ hn _ hφ => Kinetic.shift (hf.kinetic Γ γ hn _ (hφ.shift S))
  · exact fun _ hψ => Mass.shift (hf.mass _ (hψ.shift S))

/-- Join a finite solution to a solution of the restarted problem. -/
theorem restart (hf : Renormalized ε 0 U F) (hg : Global ε 0 G) (he : G 0 = F U) :
    Global ε 0 (join U F (shift U G)) := by
  refine hf.glue_global (hg.shift U) ?_
  exact ae_of_all _ fun z => by simp [shift,he]

end BoltzmannBlowup.Fluid.Renormalized
