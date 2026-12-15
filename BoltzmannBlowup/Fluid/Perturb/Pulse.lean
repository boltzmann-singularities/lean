module

public import BoltzmannBlowup.Fluid.Perturb.Absorption

/-!
# Gradient estimates for the attenuated pulse

In `eq:control` the first derivative costs one packet derivative.
In `eq:error` the large free derivative gains the decay of the
absorption error. A derivative on the multiplier retains N_p.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B c δ E D L t : ℝ} {F G H : Gas} {d : Bool} {x v : Vel}

private theorem narrow_subordinate (ε T t : ℝ) (x v : Vel) :
    narrow ε T decayP t x v ≤ narrow ε T decayQ t x v :=
  mul_le_mul_of_nonneg_right (decay_mono (by norm_num [decayP,decayQ]) v)
    (Real.rpow_nonneg (bracket_pos _).le _)

/-- Multiplication by the attenuation error gains b powers of velocity decay. -/
theorem narrow_times_power (ε T t : ℝ) (x v : Vel) :
    bracket v ^ (-transportB) * narrow ε T decayQ t x v =
      narrow ε T (decayQ + transportB) t x v := by
  rw [narrow,narrow,← mul_assoc,← Real.rpow_add (bracket_pos _),
    show -transportB + -decayQ = -(decayQ + transportB) by ring]

private theorem pulse_bound (hH : Pulse.Bounds ε T δ d H)
    (hc : DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x)
    (hb : |coefficient ε T F t x v| ≤ E)
    (hd : ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ D) (i : Fin 3) :
    |Pulse.dx (pulse ε T H F) i t x v| ≤ (δ*D + E*δ) * narrow ε T decayQ t x v := by
  have hh : |H t x v| ≤ δ * narrow ε T decayP t x v := by
    rw [abs_of_nonneg (hH.nonneg _ _ _)]; exact hH.value _ _ _
  have hδ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh)
    (narrow_pos _ _ _ _ _ _)
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left (narrow_subordinate _ _ _ _ _) hδ)
  have h₂ : |Pulse.dx (coefficient ε T F) i t x v| ≤ D := (abs_axis_le _ _).trans hd
  rw [pulse_dx hH t hc i]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁))
    (mul_le_mul hb (hH.gradient i t x v) (abs_nonneg _) ((abs_nonneg _).trans hb))).trans_eq
      (by ring)

private theorem pulse_error (hH : Pulse.Bounds ε T δ d H) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hc : DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x)
    (hb : |coefficient ε T F t x v - leading ε T t| ≤ L * bracket v ^ (-transportB))
    (hd : ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ D) (i : Fin 3) :
    |Pulse.dx (pulse ε T H F) i t x v - leading ε T t * Pulse.dx H i t x v| ≤
      (δ*D + L*δ) * (narrow ε T (decayQ+transportB) t x v + narrow ε T decayP t x v) := by
  have hh : |H t x v| ≤ δ * narrow ε T decayP t x v := by
    rw [abs_of_nonneg (hH.nonneg _ _ _)]; exact hH.value _ _ _
  have h₂ : |Pulse.dx (coefficient ε T F) i t x v| ≤ D := (abs_axis_le _ _).trans hd
  have hD := (abs_nonneg _).trans h₂
  rw [pulse_dx hH t hc i, add_sub_assoc, ← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hh h₂ (abs_nonneg _) ((abs_nonneg _).trans hh))
    (mul_le_mul hb (hH.gradient i t x v) (abs_nonneg _) ((abs_nonneg _).trans hb))).trans ?_
  have ha := narrow_pos ε T decayP t x v
  have hv := narrow_pos ε T decayQ t x v
  have hw := bracket_pos v
  rw [← narrow_times_power]
  linarith only [show 0 ≤ δ*D*(bracket v ^ (-transportB) * narrow ε T decayQ t x v)
    by positivity, show 0 ≤ L*δ*narrow ε T decayP t x v by positivity]

/-- The estimates on the multiplier yield the derivative of the pulse
and the more precise error bound used for the moments. -/
theorem pulse_estimates (hH : Pulse.Bounds ε T δ d H) (hδ : 0 ≤ δ)
    (hF : Perturbation ε T U B c δ d G H F) (hU : T ≤ U) (hD : 0 < D)
    (hd : ∀ t ∈ Ico 0 T, ∀ x v, DifferentiableAt ℝ (fun y => action ε F t y v) x ∧
      ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ D)
    (he : Attenuation ε T F) :
    (∀ t ∈ Ico 0 T, ∀ x v, DifferentiableAt ℝ (fun y => pulse ε T H F t y v) x) ∧
    (∃ C > (0:ℝ), ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx (pulse ε T H F) i t x v| ≤ C * narrow ε T decayQ t x v) ∧
    (∃ C > (0:ℝ), ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx (pulse ε T H F) i t x v - leading ε T t * Pulse.dx H i t x v| ≤
        C * (narrow ε T (decayQ + transportB) t x v + narrow ε T decayP t x v)) := by
  obtain ⟨L,hL,hl⟩ := he
  let E := Real.exp (T/ε^2)
  let M := E*((ε^2)⁻¹*D)
  let K := E*(ε^2)⁻¹*L
  have hc (t) (ht : t ∈ Ico 0 T) (x v) := action_nonneg hF ⟨ht.1,ht.2.le.trans hU⟩ x v
  have hg (t) (ht : t ∈ Ico 0 T) (x v) :=
    coefficient_derivative (T := T) (hc _ ht x v) (hd _ ht x v).1 (hd _ ht x v).2
  have hE : 0 < E := Real.exp_pos _
  have hK : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨fun t ht x v => ?_,⟨δ*M+E*δ+1,by positivity,fun i t ht x v => ?_⟩,
    ⟨δ*M+K*δ+1,by positivity,fun i t ht x v => ?_⟩⟩
  · exact (spatial_differentiable ((hH.smooth t).differentiable (by simp)) v x).mul
      (hg t ht x v).1
  · have hl' : |coefficient ε T F t x v| ≤ E := by
      rw [abs_of_pos (show 0 < coefficient ε T F t x v from Real.exp_pos _)]
      exact coefficient_le (hc _ ht _ _)
    exact (pulse_bound hH (hg _ ht _ _).1 hl' (hg _ ht _ _).2 i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (narrow_pos _ _ _ _ _ _).le)
  · have he' := coefficient_error (T := T) ht.1 (hc t ht x v) (hl t ht x v)
    exact (pulse_error hH hδ hK (hg _ ht _ _).1 he' (hg _ ht _ _).2 i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (add_nonneg (narrow_pos _ _ _ _ _ _).le (narrow_pos _ _ _ _ _ _).le))

end BoltzmannBlowup.Fluid.Perturb
