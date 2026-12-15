module

public import BoltzmannBlowup.Fluid.Conclusion.Zero

/-!
# Classical equation and continuation across the focus

Before the focus both terms in `eq:BE` exist pointwise. The
time singularity of the mass estimate in `eq:mass` is integrable
on either side, giving the density control used for the local
continuation in Remark 3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Mild
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B c δ : ℝ} {d : Bool} {G H F : Gas}

/-- Uniform boundedness, the classical equation and absolute convergence
of both collision integrals and of the velocity moment. -/
theorem perturbed_classical (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hU' : U ≤ T+1) (hB : 0 ≤ B) (h : Perturbation ε T U B c δ d G H F)
    (hr : Classical.Regularity ε T F) : ClassicalSolution ε T F := by
  have hs : Ico 0 T ⊆ Icc 0 U := fun _ ht => ⟨ht.1,ht.2.le.trans hU⟩
  refine ⟨⟨B*2,fun t ht x v => (le_abs_self _).trans ((h.bound t (hs ht) x v).trans
    (mul_le_mul_of_nonneg_left (Gain.envelope_le_two _ _ _ _ _) hB))⟩,
    fun t ht => h.positive _ (hs ht),hr.joint,hr.phase,?_,
    fun t ht y v => (h.flow _ (hs ht) ht.2.ne y v).mono hs⟩
  intro t ht x
  obtain ⟨D,hD⟩ := kernel_bounds hε hT.le hU'
  have hw := h.toSolution.weighted
  have hm := hw.joint.measurable (hs ht) x
  have ht' : t ∈ regularTimes T U := ⟨hs ht,ht.2.ne⟩
  refine ⟨(hD.number hB hw ht' x).integrable hm,?_,
    fun v => (hD.plus hB hB hw hw ht' x v).integrable hm hm⟩
  obtain ⟨w,hi,hb⟩ := hr.moments 0 t ht ‖x‖
  refine hi.mono' (hm.smul measurable_id).aestronglyMeasurable (.of_forall fun v => ?_)
  have hx := hb t ⟨ht.1,le_rfl⟩ x v le_rfl
  rw [Classical.jet,norm_iteratedFDeriv_zero,Function.uncurry_apply_pair] at hx
  rw [norm_smul,mul_comm]
  exact (mul_le_mul_of_nonneg_right ((norm_le_bracket v).trans
    (le_self_pow₀ (bracket_one v) (by decide))) (norm_nonneg _)).trans hx

/-- The weighted mild solution belongs to the local continuation class of Remark 3. -/
theorem perturbed_continued (hε : 0 < ε) (hT : 0 < T) (hU : T < U)
    (hU' : U ≤ T+1) (hB : 0 ≤ B) (h : Perturbation ε T U B c δ d G H F)
    (ht : Moments.Trace ε U F) : Continued ε T F := by
  obtain ⟨D,hD⟩ := kernel_bounds hε hT.le hU'
  refine ⟨U,hU,ht,h.positive,fun t => B * (D * timeWeight T t),
    ((Gain.integrableOn_timeWeight T 0 U).const_mul D).const_mul B,?_⟩
  filter_upwards [ae_regularTimes T U] with t hs
  intro x
  have hw := h.toSolution.weighted
  have hm := hD.number hB hw hs x
  exact ⟨hm.integrable (hw.joint.measurable hs.1 x),(le_abs_self _).trans hm.abs_le⟩

end BoltzmannBlowup.Fluid
