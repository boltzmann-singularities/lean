module

public import BoltzmannBlowup.Fluid.UniformMoment.Basic

/-!
# Uniform propagation of the background-relative moment

The comparison clock controlling the perturbation in Section 5 only
uses the common weighted ball, the local two-moment bound on the
regular family and the collision majorant. `control` fixes this clock
before any choice of the gas. This gives the uniform phase estimates
needed for `eq:integrated`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U B D : ℝ} {G : ℝ → Gas}

/-- Propagation of the exact initial two-moment distance and an absolute
bound on the fluctuation. No derivatives of the pulse enter here. -/
theorem control (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hG : RegularFamily ε U G) :
    ∃ C > (0 : ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ parameters ε → 0 < c → δ ≤ D → Pulse.Bounds ε T δ d H →
      Mild.Perturbation ε T U B c δ d (G a) H F →
      Control ε T U B c C F ∧
      ∀ t ∈ Icc 0 U, Bound 2 (F t - G a t) (C * phaseNorm 2 (F 0 - G a 0)) := by
  obtain ⟨K,hk⟩ := Mild.kernel_bounds hε hT hU
  obtain ⟨R,hR,hs⟩ := regular_solution hε hT hU le_rfl hG
  obtain ⟨P,hP,hp⟩ := regular_moment hG
  obtain ⟨A,hA,hg⟩ := regular_phase hG
  let Q := Mild.clock T (growth ε (B+R) P K) U
  let E := Real.exp (T / ε ^ 2)
  have hQ : 0 < Q := Mild.clock_pos _ _ _
  have hE : 0 < E := Real.exp_pos _
  let C := Q + Q * (E * D) + A
  refine ⟨C, by unfold C; positivity, fun {a c δ d H F} ha hc hδ hH hF => ?_⟩
  have h : Comparison ε T U (B+R) P K F (G a) :=
    ⟨hε, hT, hT.trans hTU, add_nonneg hB hR, hP, hk,
      solution_widen hF.toSolution (le_add_of_nonneg_right hR),
      solution_widen (hs a ha) (le_add_of_nonneg_left hB), hp a ha⟩
  have hi := initial_difference hH hF.initial
  refine ⟨⟨hF.toSolution, hε, hT, hT.trans hTU, hU, hB, hc, hF.lower, ?_⟩, ?_⟩
  · intro t ht
    have hf := (h.bound (hi.widen (mul_le_mul_of_nonneg_left hδ hE.le)) ht).add
      (hg a ha t ht)
    rw [Pi.sub_apply, sub_add_sub_cancel] at hf
    exact hf.widen (add_le_add_left (le_add_of_nonneg_left hQ.le) _)
  · intro t ht
    refine (h.bound hi.exact_norm ht).widen (mul_le_mul_of_nonneg_right ?_
      (phaseNorm_nonneg _ _))
    exact (le_add_of_nonneg_right (mul_nonneg hQ.le (mul_nonneg hE.le hD))).trans
      (le_add_of_nonneg_right hA)

end BoltzmannBlowup.Fluid.UniformMoment
