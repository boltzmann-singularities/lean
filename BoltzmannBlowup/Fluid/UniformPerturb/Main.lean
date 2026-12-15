module

public import BoltzmannBlowup.Fluid.UniformPerturb.Remainder
public import BoltzmannBlowup.Fluid.UniformPerturb.Action
public import BoltzmannBlowup.Fluid.UniformPerturb.Pulses
public import BoltzmannBlowup.Fluid.UniformPerturb.Attenuation

/-!
# Uniform pointwise perturbation estimates for the complete family

The constant in `eq:control` and `eq:error` is selected before the
regular parameter, both cutoffs, the pulse tolerance and the particular
solution. The two pulse derivative estimates also retain linear
smallness in the tolerance.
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

/-- Quantitative bounds with the actual tolerance retained in (5.3) and (6.1).
The zeroth-order estimates include all endpoints of the longer mild interval. -/
structure Estimates (ε T U C δ : ℝ) (G H F : Gas) : Prop extends Bounds ε T C G H F where
  /-- The transported narrow bound for A. -/
  pulse_value : ∀ t ∈ Icc 0 U, ∀ x v,
    |pulse ε T H F t x v| ≤ C * δ * narrow ε T decayP t x v
  /-- The broad bound for R. -/
  remainder_value : ∀ t ∈ Icc 0 U, ∀ x v,
    |remainder ε T G H F t x v| ≤ C * δ * broad (9/2) transportB x v
  /-- The estimate for the action continues across the focusing time. -/
  attenuation_closed : ∀ t ∈ Icc 0 U, ∀ x v,
    |action ε F t x v - t| ≤ C * bracket v ^ (-transportB)
  /-- The derivative of the attenuated pulse tends to zero in the narrow weight. -/
  pulse_small : ∀ t ∈ Ico 0 T, ∀ x v,
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x‖ ≤ C * δ * narrow ε T decayQ t x v
  /-- A single narrow profile suffices for the derivative error. -/
  error_small : ∀ t ∈ Ico 0 T, ∀ x v,
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x -
      leading ε T t • fderiv ℝ (fun y => H t y v) x‖ ≤
      C * δ * narrow ε T (decayQ + transportB) t x v

private theorem larger_increment {J : ℝ} (h : Moments.IncrementMass T J F)
    (hj : J ≤ C) : Moments.IncrementMass T C F :=
  fun i r hr t ht x => (h i r hr t ht x).widen
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hr.le) (timeWeight_nonneg ..))

/-- Pointwise estimates with common constants for all regular family
parameters and both density behaviours. They require just the free bounds,
so no current matching assumption is imposed on an upper truncation. -/
theorem Family.estimates (h : Family ε T U B D G) :
    ∃ C > (0:ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ Regular.parameters ε → 0 ≤ δ → δ ≤ D → Pulse.Bounds ε T δ d H →
      Perturbation ε T U B c δ d (G a) H F → Classical.Regularity ε T F →
      Estimates ε T U C δ (G a) H F := by
  obtain ⟨_,hk⟩ := kernel h.knudsen h.focus.le h.upper
  obtain ⟨A,hA,ha⟩ := h.increments hk
  obtain ⟨J,hJ,hj⟩ := terms h.radius hA hk
  obtain ⟨R,_,hr⟩ := h.remainder_gradient hk hA
  obtain ⟨L,hL,hl⟩ := h.action_gradient hJ
  obtain ⟨V,_,hv⟩ := h.attenuation
  obtain ⟨_,W,_,_,hw⟩ := h.absorption
  let E := Real.exp (T/ε^2)
  let X := E * ((ε^2)⁻¹ * L)
  let Y := max E W
  let Z := X + 3*Y
  have hE : 0 < E := Real.exp_pos _
  have hY : E ≤ Y := le_max_left ..
  have hZ : 0 ≤ Z := add_nonneg (by unfold X; positivity)
    (mul_nonneg (by norm_num) (hE.le.trans hY))
  obtain ⟨C,hB,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := ((eventually_ge_atTop B).and
    ((eventually_ge_atTop (257*A)).and ((eventually_ge_atTop J).and
    ((eventually_ge_atTop R).and ((eventually_ge_atTop L).and
    ((eventually_ge_atTop V).and ((eventually_ge_atTop Y).and
    ((eventually_ge_atTop X).and ((eventually_ge_atTop Z).and
    (eventually_ge_atTop (Z*D))))))))))).exists
  have hC := h.radius.trans_le hB
  refine ⟨C,hC,?_⟩
  intro a c δ d H F hb hδ hδD hh hf hd
  have hm : Member ε T U B D G a H F := ⟨hb,c,δ,d,hδ,hδD,hh,hf⟩
  have hs := ha hm
  obtain ⟨ht,hi⟩ := hj hs
  have hu {t : ℝ} (h' : t ∈ Ico 0 T) : t ∈ Icc 0 U := ⟨h'.1,h'.2.le.trans h.reach⟩
  have hn (t) (h' : t ∈ Ico 0 T) (x v) := Perturb.action_nonneg hf (hu h') x v
  have hat := hl hf.toSolution hd ht
  have hco (t) (h' : t ∈ Ico 0 T) (x v) :=
    coefficient_derivative (T := T) (hn t h' x v) (hat t h' x v).1 (hat t h' x v).2
  have hce (t) (h' : t ∈ Ico 0 T) (x v) :
      |coefficient ε T F t x v - leading ε T t| ≤ Y * bracket v ^ (-transportB) :=
    (hw hm t (hu h') x v).2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (bracket_pos v).le _))
  have hp (t) (h' : t ∈ Ico 0 T) (x v) := pulse_gradients hh hδ (hn t h' x v)
    (hco t h' x v).1 (hce t h' x v) (hco t h' x v).2 hY
  have hiz : Z*δ ≤ C := (mul_le_mul_of_nonneg_left hδD hZ).trans h₉
  have hdF (t) (h' : t ∈ Ico 0 T) (x v) :=
    spatial_differentiable ((hd.phase _ h').differentiable (by simp)) v x
  have hdef (t) (h' : t ∈ Icc 0 U) (x v) :=
    (hv hm t h' x v).trans (mul_le_mul_of_nonneg_right h₅
      (Real.rpow_nonneg (bracket_pos v).le _))
  have hsize := mul_le_mul_of_nonneg_right hB hδ
  have hsmall := mul_le_mul_of_nonneg_right h₈ hδ
  refine ⟨⟨hC,fun t h' x v => ⟨hdF t h' x v,(hp t h' x v).1⟩,?_,
    larger_increment (hi h.reach) h₂,fun t h' x v => hdef t (hu h') x v,
    fun t h' x v => ⟨(hat t h' x v).1,(hat t h' x v).2.trans h₄⟩,?_,
    fun t h' x v => ⟨(hco t h' x v).1,(hco t h' x v).2.trans h₇⟩,?_,?_,?_⟩,?_,?_,hdef,?_,?_⟩
  · exact fun t h' x v => (hs.derivative (hu h') x v).trans
      (mul_le_mul_of_nonneg_right h₁ (weight_pos ..).le)
  · exact fun t h' x v => (hce t h' x v).trans
      (mul_le_mul_of_nonneg_right h₆ (Real.rpow_nonneg (bracket_pos v).le _))
  · exact fun t h' x v => (hp t h' x v).2.1.trans
      (mul_le_mul_of_nonneg_right hiz (narrow_pos ..).le)
  · intro t h' x v
    have hg := spatial_differentiable ((h.regular.phase _ hb _ (hu h')).differentiable (by simp)) v x
    exact ⟨((hdF t h' x v).sub hg).sub (hp t h' x v).1,
      (hr hm hs t (hu h') x v).trans (mul_le_mul_of_nonneg_right h₃ (tail_pos _).le)⟩
  · exact fun t h' x v => (hp t h' x v).2.2.trans (mul_le_mul hiz
      (le_add_of_nonneg_right (narrow_pos ..).le) (narrow_pos ..).le hC.le)
  · exact fun t h' x v => (hf.pulse_bound t h' x v).trans
      (mul_le_mul_of_nonneg_right hsize (narrow_pos ..).le)
  · exact fun t h' x v => (hf.remainder_bound t h' x v).trans
      (mul_le_mul_of_nonneg_right hsize (broad_pos ..).le)
  · exact fun t h' x v => (hp t h' x v).2.1.trans
      (mul_le_mul_of_nonneg_right hsmall (narrow_pos ..).le)
  · exact fun t h' x v => (hp t h' x v).2.2.trans
      (mul_le_mul_of_nonneg_right hsmall (narrow_pos ..).le)

/-- A single C for the spatial derivatives, absorption and first moments
of increments, before fixing any of the variable data. -/
theorem uniform (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U)
    (hU : U ≤ T+1) (hB : 0 < B) (hD : 0 ≤ D) (hG : Regular.RegularFamily ε U G) :
    ∃ C > (0:ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ Regular.parameters ε → 0 ≤ δ → δ ≤ D → Pulse.Bounds ε T δ d H →
      Perturbation ε T U B c δ d (G a) H F → Classical.Regularity ε T F →
      Bounds ε T C (G a) H F := by
  obtain ⟨C,hC,h⟩ := Family.estimates ⟨hε,hT,hTU,hU,hB,hD,hG⟩
  exact ⟨C,hC,fun ha hδ hd hh hf hr => (h ha hδ hd hh hf hr).toBounds⟩

end BoltzmannBlowup.Fluid.UniformPerturb
