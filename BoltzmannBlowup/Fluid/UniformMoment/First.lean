module

public import BoltzmannBlowup.Fluid.UniformMoment.Rate

/-!
# Common derivative moments of the gas and the attenuated pulse

The Gronwall estimate before `eq:integrated` starts from a uniform
difference-quotient bound on the prepared datum. We integrate the
product rule for the attenuated pulse using its two input moments
and the uniform derivative bound on the absorption multiplier.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U B c D L K δ a J : ℝ} {G : ℝ → Gas} {H F : Gas} {d : Bool}

private theorem free_derivative (hH : Pulse.Bounds ε T δ d H) (t : ℝ) (i : Fin 3) :
    Bound (7 / 4) (Pulse.dx H i t) δ :=
  ⟨(dx_continuous (hH.smooth t) i).measurable, (hH.gradient_moment i t).1,
    (hH.gradient_moment i t).2⟩

/-- Uniform derivative cost of the compensated initial pulse. -/
theorem initial (hG : RegularFamily ε U G) (ha : a ∈ parameters ε) (hU : 0 ≤ U)
    (hg : ∀ i, Bound 2 (Pulse.dx (G a) i 0) J) (hD : δ ≤ D) (hH : Pulse.Bounds ε T δ d H)
    (hF : ∀ x v, F 0 x v = G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v)
    (i : Fin 3) (r : ℝ) (hr : 0 < r) :
    Bound (7 / 4) (increment i r F 0) (r * (J + Real.exp (T / ε ^ 2) * D)) := by
  let E := Real.exp (T / ε ^ 2)
  have hE : 0 < E := Real.exp_pos _
  have h₁ := ((hg i).lower (show (7:ℝ) / 4 ≤ 2 by norm_num)).increment
    (hG.phase a ha 0 ⟨le_rfl, hU⟩) hr.le
  have h₂ := (((free_derivative hH 0 i).widen hD).increment (hH.smooth 0) hr.le).scale E
  have he : increment i r F 0 =
      increment i r (G a) 0 + (fun x v => E * increment i r H 0 x v) := by
    funext x v
    simp only [increment, Pi.add_apply, hF, E]
    ring
  rw [he]
  refine (h₁.add h₂).widen ?_
  rw [abs_of_pos hE]
  exact le_of_eq (by unfold E; ring)

/-- Uniform derivative moment of the full gas. The value of the constant
is fixed by the regular family, the common ball, the increment mass bound
and upper bounds on the initial pulse and the global second moment. -/
theorem solution (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hG : RegularFamily ε U G) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∀ {a c δ : ℝ} {d : Bool} {H F : Gas},
      a ∈ parameters ε → δ ≤ D → Pulse.Bounds ε T δ d H →
      Mild.Perturbation ε T U B c δ d (G a) H F → Control ε T U B c L F →
      UniformPerturb.Bounds ε T K (G a) H F →
      ∀ t ∈ Ico 0 T, ∀ i, Bound (7 / 4) (Pulse.dx F i t) C := by
  obtain ⟨A,hA,hg⟩ := regular_dx hG
  obtain ⟨R,hR,hr⟩ := rate hε hT hTU hU hB hL hK
  let J := A + Real.exp (T / ε ^ 2) * D
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨2 * (J + 1) * Mild.clock T (2 * R) U,
    mul_pos (by positivity) (Mild.clock_pos _ _ _),
    fun {a c δ d H F} ha hδ hH hF h hu t ht i => ?_⟩
  have hi := initial hG ha h.endpoint (hg a ha 0 ⟨le_rfl,h.endpoint⟩) hδ hH hF.initial i
  exact Bound.of_increments (fun x v => (hu.differentiable t ht x v).1)
    (fun r hp => h.incremental hTU hR (hr h hu.increments) i hp hJ (hi r hp) ht)

/-- The two terms in the product rule cost, respectively, the free
pulse size times the coefficient derivative and the derivative size
times the initial compensation. -/
theorem attenuated {G : Gas} (hTU : T ≤ U) (hδ : 0 ≤ δ)
    (hH : Pulse.Bounds ε T δ d H) (hF : Mild.Perturbation ε T U B c δ d G H F)
    (h : Control ε T U B c L F) (hu : UniformPerturb.Bounds ε T K G H F)
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin 3) :
    Bound (7 / 4) (Pulse.dx (Mild.pulse ε T H F) i t)
      ((K + Real.exp (T / ε ^ 2)) * δ) := by
  have he := Real.exp_pos (T / ε ^ 2)
  have h₁ := ((pulse_moment hH t).lower (show (7:ℝ) / 4 ≤ 2 by norm_num)).scale K
  have h₂ := (free_derivative hH t i).scale (Real.exp (T / ε ^ 2))
  obtain ⟨_,_,hp⟩ := h.pulse_dx hTU hu.pos.le hu.increments hδ hH hF hu.spatial
  refine (h₁.add_of_le h₂ (hp t ht i).measurable (fun x v => ?_)).widen ?_
  · obtain ⟨hd,hk⟩ := hu.coefficient_derivative t ht x v
    rw [Perturb.pulse_dx hH t hd i]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hu.pos, abs_of_pos he, mul_comm |H t x v|]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((Perturb.abs_axis_le x i).trans hk) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (h.attenuation_le ⟨ht.1, ht.2.le.trans hTU⟩ x v)
        (abs_nonneg _))
  · rw [abs_of_pos hu.pos, abs_of_pos he, add_mul]

end BoltzmannBlowup.Fluid.UniformMoment
