module

public import BoltzmannBlowup.Fluid.Moments.Action

/-!
# Global first moments of the attenuated pulse

The estimates on the pulse `eq:data` survive the multiplication
in `eq:split`. We control the first differences of the product
before taking a limit. This preserves the full integrability of
the pulse at large positions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {ε T U B c D L δ t r : ℝ} {F G H : Gas} {b : Bool}

namespace Control

/-- The full second moment of the attenuated pulse. -/
theorem pulse_bound (h : Control ε T U B c D F) (hH : Pulse.Bounds ε T δ b H)
    (hF : Mild.Perturbation ε T U B c δ b G H F) (ht : t ∈ Icc 0 U) :
    Bound 2 (Mild.pulse ε T H F t) (Real.exp (T / ε ^ 2) * δ) := by
  have hp : Mild.Joint (Icc 0 U) (Mild.pulse ε T H F) := hF.pulse_continuous
  have hb := (pulse_moment hH t).scale (Real.exp (T / ε ^ 2))
  rw [abs_of_pos (Real.exp_pos _)] at hb
  refine hb.mono (hp.phase ht).measurable le_rfl (fun x v => ?_)
  change |H t x v * attenuation ε T F t x v| ≤ _
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h.attenuation_le ht x v) (abs_nonneg _)

private theorem product_increment (H Y : Gas) (i : Fin 3) (x v : Vel) :
    increment i r (H * Y) t x v =
      Y t (x+r • axis i) v * increment i r H t x v +
      increment i r Y t x v * H t x v := by
  simp only [increment,Pi.mul_apply]
  ring

/-- First differences of the attenuated pulse in the derivative norm. -/
theorem pulse_increment (h : Control ε T U B c D F) (hTU : T ≤ U)
    (hL : 0 ≤ L) (hm : IncrementMass T L F) (hδ : 0 ≤ δ)
    (hH : Pulse.Bounds ε T δ b H) (hF : Mild.Perturbation ε T U B c δ b G H F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i r, 0 < r → ∀ t ∈ Ico 0 T,
      Bound (7/4) (increment i r (Mild.pulse ε T H F) t) (r * K) := by
  obtain ⟨K,hK,hk⟩ := h.attenuation_bound hTU hL hm
  let E := Real.exp (T / ε ^ 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨(E + K) * δ, by positivity, fun i r hr t ht => ?_⟩
  have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hTU⟩
  have hh : Bound (7 / 4) (Pulse.dx H i t) δ :=
    ⟨(dx_continuous (hH.smooth t) i).measurable, (hH.gradient_moment i t).1,
      (hH.gradient_moment i t).2⟩
  have hi := (hh.increment (hH.smooth t) hr.le).scale E
  have hu := ((pulse_moment hH t).lower (show (7:ℝ)/4 ≤ 2 by norm_num)).scale (r*K)
  have hv := h.pulse_bound hH hF ht'
  have hmeas : Measurable (Function.uncurry (increment i r (Mild.pulse ε T H F) t)) :=
    (hv.translate (r • axis i)).measurable.sub hv.measurable
  refine (hi.add_of_le hu hmeas (fun x v => ?_)).widen ?_
  · change |increment i r (H * attenuation ε T F) t x v| ≤ _
    rw [product_increment]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg (mul_nonneg hr.le hK)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (h.attenuation_le ht' _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hk i r hr t ht x v) (abs_nonneg _))
  · rw [abs_of_pos hE, abs_of_nonneg (mul_nonneg hr.le hK)]
    exact le_of_eq (by ring)

/-- Global derivative moment of the attenuated pulse. -/
theorem pulse_dx (h : Control ε T U B c D F) (hTU : T ≤ U)
    (hL : 0 ≤ L) (hm : IncrementMass T L F) (hδ : 0 ≤ δ)
    (hH : Pulse.Bounds ε T δ b H) (hF : Mild.Perturbation ε T U B c δ b G H F)
    (hs : Spatial ε T F (Mild.pulse ε T H F)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ico 0 T, ∀ i,
      Bound (7/4) (Pulse.dx (Mild.pulse ε T H F) i t) K := by
  obtain ⟨K,hK,hk⟩ := h.pulse_increment hTU hL hm hδ hH hF
  exact ⟨K,hK,fun t ht i => Bound.of_increments
    (fun x v => (hs.differentiable t ht x v).2) (fun r hr => hk i r hr t ht)⟩

end Control

end BoltzmannBlowup.Fluid.Moments
