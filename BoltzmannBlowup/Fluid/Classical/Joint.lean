module

public import BoltzmannBlowup.Fluid.Classical.Phase
public import BoltzmannBlowup.Regularity.Partial

/-!
# Joint differentiability along the flow

Section 5, `eq:control`. In free coordinates the mild equation supplies
the time derivative directly. Joint continuity of the phase derivatives
and the signed collision source makes the first derivative continuous,
including the initial trace. We then invert the smooth change of
coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {ε T S U B : ℝ} {F : Gas}

private theorem partials {f g : ℝ → Phase → ℝ} (hS : 0 < S)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 S ×ˢ univ))
    (ht : ∀ t ∈ Ioo 0 S, ∀ z, HasDerivAt (fun s => f s z) (g t z) t)
    (hp : ∀ v : Phase, ∃ a : ℝ → Phase → ℝ,
      ContinuousOn (Function.uncurry a) (Icc 0 S ×ˢ univ) ∧
      ∀ t ∈ Ioo 0 S, ∀ z, HasLineDerivAt ℝ (f t) (a t z) z v) :
    ContDiffOn ℝ 1 (Function.uncurry f) (Icc 0 S ×ˢ univ) := by
  let E := fun b : ℝ → Phase → ℝ => ContinuousOn (Function.uncurry b) (Icc 0 S ×ˢ univ)
  have hE : BoltzmannBlowup.Regular.LinearFamily S E :=
    ⟨continuousOn_const,fun _ h => h,fun _ _ h h' => ContinuousOn.add h h',
      fun a _ h => ContinuousOn.const_mul h a⟩
  obtain ⟨D,hD,hd⟩ := hE.slab_rule (F := f) hS hf ⟨g,hg,ht⟩ hp
  rw [← zero_add (1 : ℕ∞ω),contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro p hp'
  rw [insert_eq_of_mem hp']
  exact ⟨_,self_mem_nhdsWithin,by simp,D,hd,contDiffOn_zero.mpr (hE.continuousOn_map hD)⟩

/-- Joint continuity of the first phase derivative in the space of linear maps. -/
theorem PhaseRegular.continuous_fderiv (h : PhaseRegular ε T F) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (Function.uncurry (F p.1)) p.2)
      (Ico 0 T ×ˢ univ) := by
  have hc := (continuousMultilinearCurryFin1 ℝ Phase ℝ).continuous.comp_continuousOn
    (h.continuous 1)
  refine hc.congr fun _ _ => ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Function.comp_apply,continuousMultilinearCurryFin1_apply,Function.uncurry,jet,
    iteratedFDeriv_one_apply]
  rfl

/-- Joint differentiability on a closed pre-focusing interval. -/
theorem PhaseRegular.joint_closed (h : PhaseRegular ε T F)
    (hε : 0 < ε) (hS : 0 < S) (hST : S < T) (hB : 0 ≤ B)
    (hF : Mild.Solution ε T S B F) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Icc 0 S ×ˢ univ) := by
  obtain ⟨_,hk⟩ := Mild.kernel_bounds (U := S) hε (hS.trans hST).le (by linarith)
  have hs := (hk.signed_source hε hB hF.weighted).joint
  unfold Mild.Joint at hs
  let f (t : ℝ) := Function.uncurry (F t) ∘ shear ε t
  let g (t : ℝ) := Function.uncurry (Mild.signed ε F t) ∘ shear ε t
  let L (p : ℝ × Phase) := (p.1,shear ε p.1 p.2)
  have hL : ContinuousOn L (Icc 0 S ×ˢ univ) := by
    simp only [L,shear_apply,freeX]
    fun_prop
  have hf : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ) :=
    hF.continuous.comp hL (fun _ hq => ⟨hq.1,mem_univ _⟩)
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 S ×ˢ univ) :=
    hs.comp hL (fun _ hq => ⟨⟨hq.1,(hq.1.2.trans_lt hST).ne⟩,mem_univ _⟩)
  have ht (t : ℝ) (ht : t ∈ Ioo 0 S) (z : Phase) : HasDerivAt (fun s => f s z) (g t z) t :=
    (hF.flow t ⟨ht.1.le,ht.2.le⟩ (ht.2.trans hST).ne z.1 z.2).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hf' : ContDiffOn ℝ 1 (Function.uncurry f) (Icc 0 S ×ˢ univ) := by
    apply partials hS hf hg ht
    intro v
    let a (t : ℝ) (z : Phase) := fderiv ℝ (Function.uncurry (F t)) (shear ε t z) (shear ε t v)
    refine ⟨a,?_,?_⟩
    · exact (h.continuous_fderiv.comp hL
        (fun _ hq => ⟨⟨hq.1.1,hq.1.2.trans_lt hST⟩,mem_univ _⟩)).clm_apply
          (g := fun p : ℝ × Phase => shear ε p.1 v) (by simp only [shear_apply,freeX]; fun_prop)
    · intro t ht z
      have hd := (h.smooth t ⟨ht.1.le,ht.2.trans hST⟩).differentiable (by simp)
      exact (((hd (shear ε t z)).hasFDerivAt.comp z (shear ε t).hasFDerivAt).hasLineDerivAt v)
  let R (p : ℝ × Phase) := (p.1,shear ε (-p.1) p.2)
  have hR : ContDiffOn ℝ 1 R (Icc 0 S ×ˢ univ) := by
    simp only [R,shear_apply,freeX]
    fun_prop
  refine (hf'.comp hR (fun _ hq => ⟨hq.1,mem_univ _⟩)).congr ?_
  intro p _
  simp only [R,Function.uncurry,f,Function.comp_apply,shear_apply,Mild.freeX_add,
    add_neg_cancel,Mild.freeX_zero]

/-- The full first derivative before focusing, including at time zero. -/
theorem PhaseRegular.joint (h : PhaseRegular ε T F)
    (hε : 0 < ε) (hTU : T ≤ U) (hB : 0 ≤ B) (hF : Mild.Solution ε T U B F) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (Ico 0 T ×ˢ univ) := by
  intro p hps
  obtain ⟨S,htS,hST⟩ := exists_between hps.1.2
  have hh := h.joint_closed hε (hps.1.1.trans_lt htS) hST hB (hF.restrict (hST.le.trans hTU))
  refine (hh p ⟨⟨hps.1.1,htS.le⟩,hps.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds htS)] with q hq hq'
  exact ⟨⟨hq.1.1,hq'.le⟩,hq.2⟩

end BoltzmannBlowup.Fluid.Classical
