module

public import BoltzmannBlowup.Fluid.UniformPerturb.Main
public import BoltzmannBlowup.Fluid.Classical.Main

/-!
# Classical regularity of exact truncated solutions

For the exact finite truncations of `eq:datum`, the constant sequence
of initial data already has the full ordinary and moving regularity.
Thus the classical propagation theorem applies to each such solution
without any assumption about current matching.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}

variable {u w : Field} {c δ δ' : ℝ} {d : Bool}

/-- Rapid initial data which agree with M for large positions qualify
for the regularity argument using constant approximants. -/
theorem constant_data (hr : Classical.Rapid (Function.uncurry (F 0)))
    {R : ℝ} (hR : 0 < R) (hs : ∀ x v, R ≤ ‖x‖ → F 0 x v = M v) (ε T : ℝ) :
    Classical.Data ε T F (fun _ => F) := by
  refine Classical.Data.of_joint (fun _ => hr) (fun η hη => .of_forall fun _ x v => ?_)
    (fun m => ?_) (fun m => ?_)
  · rw [sub_self,abs_zero]
    exact mul_nonneg hη.le (Gain.envelope_pos ..).le
  · obtain ⟨K,hK,hk⟩ := hr.ordinary ε T m
    exact ⟨K,hK,fun _ => hk⟩
  · obtain ⟨K,hK,hk⟩ := hr.joint hR hs ε T m
    exact ⟨K,hK,fun _ => hk⟩

/-- Exact solutions driven by a compact free pulse are classical up to
the focus. All finite cuts in Section 5 have this property. -/
theorem compact_classical (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hB : 0 ≤ B)
    (hg : Regular.Background ε T U δ' u G) (ha : a ∈ Regular.parameters ε)
    (hh : Pulse.Bounds ε T δ d H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Perturbation ε T U B c δ d (G a) H F) : Classical.Regularity ε T F := by
  have hz : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,hT.le.trans hTU⟩
  have hG : Classical.Rapid (Function.uncurry (G a 0)) := by
    refine ⟨hg.phase a ha 0 hz,?_⟩
    intro m k
    obtain ⟨L,hL,hl⟩ := hg.velocity m k
    exact ⟨L,hL,hl a ha 0 hz⟩
  have hr : Classical.Rapid (Function.uncurry (F 0)) := by
    have he : Function.uncurry (F 0) = (fun z : Phase =>
        Function.uncurry (G a 0) z + Real.exp (T/ε^2) * Function.uncurry (H 0) z) :=
      funext fun _ => hf.initial _ _
    rw [he]
    exact hG.combine (Classical.compact_rapid (hh.smooth 0) hc) (Real.exp_pos _).le
  obtain ⟨R,hR,hg'⟩ := hg.support
  have hk : IsCompact (tsupport (Function.uncurry (H 0))) := hc
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (f := fun z : Phase => z.1)
    continuous_fst.continuousOn
  have hP : 0 < max R (L+1) := lt_max_of_lt_left hR
  refine Classical.propagation hε hT hTU hB hf.toSolution (constant_data hr hP ?_ ε T)
  intro x v hx
  have hne : (x,v) ∉ tsupport (Function.uncurry (H 0)) := by
    intro hs
    have hl : ‖x‖ ≤ L := hL (x,v) hs
    exact (lt_add_one L).not_ge ((max_le_iff.mp hx).2.trans hl)
  have he : H 0 x v = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry (H 0)) hne
  rw [hf.initial,hg' _ ha x v (max_le_iff.mp hx).1,he,mul_zero,add_zero]

/-- A free pulse is eligible when it is either a full series or a
smooth finite pulse of compact initial support. -/
structure Eligible (ε T δ : ℝ) (d : Bool) (H : Gas) : Prop where
  /-- The common free bounds. -/
  free : Pulse.Bounds ε T δ d H
  /-- Full pulses and exact finite truncations use different ways of
  supplying the initial regularity data. -/
  source : (∃ w, Pulse.Output ε T w d δ H) ∨ HasCompactSupport (Function.uncurry (H 0))

/-- The classical hypothesis of the uniform perturbation theorem for
either a full free profile or one of its compact approximations. -/
theorem Eligible.regularity (hh : Eligible ε T δ d H)
    (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hB : 0 ≤ B)
    (hg : Regular.Background ε T U δ' u G) (ha : a ∈ Regular.parameters ε)
    (hf : Perturbation ε T U B c δ d (G a) H F) : Classical.Regularity ε T F := by
  rcases hh.source with ⟨_,ho⟩ | hc
  · exact Classical.perturbationRegularity hε hT hTU (hT.le.trans hTU) hB hg ha ho hf
  · exact compact_classical hε hT hTU hB hg ha hh.free hc hf

end BoltzmannBlowup.Fluid.UniformPerturb
