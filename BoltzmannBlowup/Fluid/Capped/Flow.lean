module

public import BoltzmannBlowup.Fluid.Capped.Limit

/-!
# Characteristic derivative of the capped mild solution

The constant-frequency integrating factor cancels from the characteristic
equation. This gives the signed version of the approximate `eq:BE`, pointwise
including at time zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n A U t : ℝ} {d : Vel → Vel → ℝ} {F : Gas}

/-- The fixed point expressed as a transported primitive. -/
theorem Approaches.primitive (hf : Approaches ε n d F) (h : Setup ε n A d)
    (ht : 0 ≤ t) (y v : Vel) :
    F t (freeX ε t y v) v = Real.exp (-(frequency ε n * t)) * (d y v +
      Mild.transportIntegral ε (forcing ε n F) t (freeX ε t y v) v) := by
  rw [hf.fixed h ht, respond_line, Mild.transportIntegral_line]

private theorem flow_slab (hf : Approaches ε n d F) (h : Setup ε n A d)
    (ht : t ∈ Icc 0 U) (y v : Vel) :
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      (source ε n F t (freeX ε t y v) v) (Icc 0 U) t := by
  have hI := hf.slab h U
  have hq := hI.forcing_source h.knudsen h.cap
  have ht' : t ∈ Mild.regularTimes (U+1) U := by rwa [regular]
  have hi := (hq.integral_flow ε ht' y v).const_add (d y v)
  have he : HasDerivAt (fun s => Real.exp (-(frequency ε n * s)))
      (Real.exp (-(frequency ε n * t)) * (-frequency ε n)) t := by
    simpa only [mul_one,Pi.neg_apply] using (((hasDerivAt_id' t).const_mul (frequency ε n)).neg.exp)
  have hm := (he.hasDerivWithinAt.mul hi).congr_of_mem
    (f₁ := fun s => F s (freeX ε s y v) v) (fun s hs => hf.primitive h hs.1 y v) ht
  have heq := (hI.slice t ht (freeX ε t y v)).jump_eq ε h.cap v
  have hj : jump ε n (F t (freeX ε t y v)) v =
      frequency ε n * F t (freeX ε t y v) v + source ε n F t (freeX ε t y v) v := heq
  convert hm using 1
  rw [forcing, exp_reverse, hj, hf.primitive h ht.1 y v]
  ring

/-- Classical transport derivative on the entire half-axis. -/
theorem Approaches.flow (hf : Approaches ε n d F) (h : Setup ε n A d)
    (ht : 0 ≤ t) (y v : Vel) :
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v)
      (source ε n F t (freeX ε t y v) v) (Ici 0) t := by
  refine (flow_slab hf h (show t ∈ Icc 0 (t+1) from ⟨ht,(lt_add_one t).le⟩) y v).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one t))]
    with s hs hs'
  exact ⟨hs,hs'.le⟩

/-- Undamped signed mild equation, pointwise on every characteristic. -/
theorem Approaches.mild (hf : Approaches ε n d F) (h : Setup ε n A d)
    (ht : 0 ≤ t) (y v : Vel) :
    F t (freeX ε t y v) v = d y v + ∫ s in Icc 0 t, source ε n F s (freeX ε s y v) v := by
  have hi := hf.slab h t
  have hs := ((hi.source_joint ε h.cap).line ε y v).integrableOn_Icc (μ := volume)
  have he := Mild.recover_integral (T := 0) le_rfl (hi.joint.line ε y v) hs
    (fun s hr => flow_slab hf h hr.1 y v) t ⟨ht,le_rfl⟩
  rw [Mild.freeX_zero, hf.initial h] at he
  exact he

/-- A solution belongs to the velocity class on every finite interval. -/
theorem Solution.slab (h : Solution ε n d F) (hU : 0 ≤ U) : ∃ B, Slab U B F := by
  obtain ⟨B,hB,hb⟩ := h.upper U hU
  refine ⟨B,hB,h.joint.mono (fun _ ht => ht.1),fun t ht x =>
    ⟨hB,h.joint.measurable ht.1 x,fun v => (h.positive t ht.1 x v).le,hb t ht x⟩⟩

/-- Continuity of the approximate density in time and position. -/
theorem Solution.rho_continuous (h : Solution ε n d F) :
    ContinuousOn (Function.uncurry (rho F)) (Ici 0 ×ˢ univ) := by
  have hr : Mild.Joint (Ici 0) (fun t x _ => rho F t x) := by
    refine global_joint fun U hU => ?_
    obtain ⟨B,hB⟩ := h.slab hU
    exact hB.rho_joint
  exact ContinuousOn.comp hr (f := fun p : ℝ × Vel => (p.1,p.2,0)) (by fun_prop)
    (fun _ hp => ⟨hp.1,trivial⟩)

end BoltzmannBlowup.Fluid.Capped
