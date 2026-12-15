module

public import BoltzmannBlowup.Fluid.CappedEntropy.Basic
public import BoltzmannBlowup.Fluid.Capped.Flow
public import BoltzmannBlowup.Fluid.Renormalized.Data

/-!
# Velocity and phase estimates for a capped solution

For the approximate problem in Remark 4 (`sec:conclude`) we subtract
the equilibrium before integrating over position. As in §5,
`eq:integrated`, this gives global integrability of the signed source
with two moments, despite the infinite mass of the background.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n U t B : ℝ} {f : Vel → Vel → ℝ} {g : Vel → ℝ} {F : Gas}

/-- Uniform second moment of a velocity slice. -/
theorem Slice.second_moment (h : Slice B g) : Moments.VBound 2 g (B * total 10) := by
  refine Moments.VBound.of_le h.meas
    ((Gain.integrable_bracket (by norm_num : (3:ℝ) < 10)).const_mul B) ?_ ?_
  · refine ae_of_all _ fun v => (mul_le_mul_of_nonneg_left (h.decay le_rfl v)
      (Moments.weight_pos 2 v).le).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add (bracket_pos v)]
    norm_num
  · rw [integral_const_mul]
    exact le_rfl

namespace Solution

variable (h : Solution ε n f F) (hf : Spatial f)

/-- On each slice the gain integrand is integrable for almost all velocities. -/
theorem collision_integrable (h : Solution ε n f F) (ht : 0 ≤ t) (x : Vel) :
    Integrable (F t x) ∧ ∀ᵐ v, Integrable (QplusTerm (F t x) (F t x) v) collisionMeasure := by
  obtain ⟨_,hs⟩ := h.slab ht
  have hi := (hs.slice t ⟨ht,le_rfl⟩ x).integrable
  exact ⟨hi,Moments.gain_int_ae hi hi⟩

/-- Quantitative phase estimate on the perturbation of equilibrium. -/
theorem deviation (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 U, Moments.Bound 2 (F t - Moments.equilibrium) D := by
  obtain ⟨C,_,hc⟩ := h.spatial hf U hU
  have hi := ((Gain.integrable_bracket (by norm_num : (3:ℝ) < 4)).const_mul C).mul_prod
    (Gain.integrable_bracket (by norm_num : (3:ℝ) < 5))
  refine ⟨_,fun t ht => Moments.Bound.of_le
    ((h.joint.phase ht.1).measurable.sub Moments.equilibrium_meas) hi ?_ le_rfl⟩
  refine ae_of_all _ fun z => (mul_le_mul_of_nonneg_left (hc t ht z.1 z.2)
    (Moments.weight_pos 2 z.2).le).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add (bracket_pos _)]
  norm_num

/-- Uniform bound on the signed collision term at every time in a finite interval. -/
theorem collision_bound (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 U, Moments.Bound 2 (Moments.collision (F t) (F t)) D := by
  obtain ⟨B,hB⟩ := h.slab hU
  obtain ⟨D,hd⟩ := h.deviation hf hU
  refine ⟨4 * (B * total 10 + 2 * Moments.moment 2 M) * D,fun t ht => ?_⟩
  have hb := (hd t ht).perturb (h.joint.phase ht.1).measurable Moments.equilibrium_meas
    (fun x => (hB.slice t ht x).second_moment.lower zero_le_two)
    (fun _ => Moments.equilibrium_moment) zero_le_two le_rfl
  rwa [Moments.collision_equilibrium,sub_zero] at hb

/-- Joint continuity of the unscaled signed collision term. -/
theorem collision_joint (h : Solution ε n f F) (hU : 0 ≤ U) :
    Mild.Joint (Icc 0 U) (fun t => Moments.collision (F t) (F t)) := by
  obtain ⟨_,hs⟩ := h.slab hU
  refine (ContinuousOn.sub hs.gain_joint (ContinuousOn.mul hs.joint hs.rho_joint)).congr ?_
  exact fun _ _ => Mild.Q_self ..

/-- The signed collision source is integrable on spacetime, including its
second velocity moment. -/
theorem weighted_source (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    Integrable (fun z : ℝ × Phase =>
      phaseWeight 2 (Moments.collision (F z.1) (F z.1)) z.2) (Renormalized.slab 0 U) := by
  obtain ⟨D,hd⟩ := h.collision_bound hf hU
  have hi : IntegrableOn (fun _ => D) (Icc 0 U) := continuousOn_const.integrableOn_Icc
  exact (Moments.phase_bounds (F := fun t => Moments.collision (F t) (F t))
    (Renormalized.continuous_meas (h.collision_joint hU)) hi
    ((ae_restrict_mem measurableSet_Icc).mono hd)).1

/-- The fluctuation is integrable with two velocity moments on each finite slab. -/
theorem deviation_integrable (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    Integrable (fun z : ℝ × Phase => phaseWeight 2 (F z.1 - Moments.equilibrium) z.2)
      (Renormalized.slab 0 U) := by
  obtain ⟨D,hd⟩ := h.deviation hf hU
  have hi : IntegrableOn (fun _ => D) (Icc 0 U) := continuousOn_const.integrableOn_Icc
  have hm : ContinuousOn (fun z : ℝ × Phase => (F z.1 - Moments.equilibrium) z.2.1 z.2.2)
      (Icc 0 U ×ˢ univ) :=
    ContinuousOn.sub (h.joint.mono fun _ ht => ht.1) (continuous_M.comp continuous_snd.snd).continuousOn
  exact (Moments.phase_bounds (F := fun t => F t - Moments.equilibrium)
    (Renormalized.continuous_meas hm) hi ((ae_restrict_mem measurableSet_Icc).mono hd)).1

end Solution
end BoltzmannBlowup.Fluid.Capped
