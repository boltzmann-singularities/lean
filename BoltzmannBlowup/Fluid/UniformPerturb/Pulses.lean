module

public import BoltzmannBlowup.Fluid.UniformPerturb.Basic

/-!
# Derivative of a pulse with homogeneous absorption removed

The same product estimate treats `eq:control` and `eq:error`.
It retains a factor of the pulse tolerance and absorbs the contribution
of the multiplier derivative into the faster of the two required bounds.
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

variable {δ L t : ℝ} {d : Bool} {x v : Vel}

/-- The gain in a velocity exponent transfers from the coefficient to
a differentiated narrow profile of the free solution. -/
theorem pulse_gradient_sub (hh : Pulse.Bounds ε T δ d H) (hδ : 0 ≤ δ)
    {μ l : ℝ} (hμ : decayQ + μ ≤ decayP) (hL : 0 ≤ L)
    (hc : DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x)
    (hb : |coefficient ε T F t x v - l| ≤ L * bracket v ^ (-μ))
    (hd : ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ D) :
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x -
      l • fderiv ℝ (fun y => H t y v) x‖ ≤
      (D + 3*L) * δ * narrow ε T (decayQ + μ) t x v := by
  have hv := bracket_pos v
  have hD := (norm_nonneg _).trans hd
  have hH : |H t x v| ≤ δ * narrow ε T (decayQ + μ) t x v := by
    rw [abs_of_nonneg (hh.nonneg ..)]
    exact (hh.value t x v).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (decay_mono hμ v) (Real.rpow_nonneg (bracket_pos _).le _)) hδ)
  have hr : bracket v ^ (-μ) * narrow ε T decayQ t x v =
      narrow ε T (decayQ + μ) t x v := by
    rw [narrow,narrow,← mul_assoc,← Real.rpow_add hv,
      show -μ + -decayQ = -(decayQ + μ) by ring]
  have hs := spatial_differentiable ((hh.smooth t).differentiable (by simp)) v x
  change ‖fderiv ℝ ((fun y => H t y v) * (fun y => coefficient ε T F t y v)) x - _‖ ≤ _
  rw [fderiv_mul hs hc,add_sub_assoc,← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hH hd (norm_nonneg _) ((abs_nonneg _).trans hH))
    (mul_le_mul hb (free_derivative hh t x v) (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [← hr]
  ring

/-- Both estimates on the pulse with a single constant, linear in
the tolerance and using the full operator norm. -/
theorem pulse_gradients (hh : Pulse.Bounds ε T δ d H) (hδ : 0 ≤ δ)
    (hn : 0 ≤ action ε F t x v)
    (hc : DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x)
    (hb : |coefficient ε T F t x v - leading ε T t| ≤ L * bracket v ^ (-transportB))
    (hd : ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ D)
    (hL : Real.exp (T / ε^2) ≤ L) :
    DifferentiableAt ℝ (fun y => pulse ε T H F t y v) x ∧
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x‖ ≤ (D + 3*L) * δ * narrow ε T decayQ t x v ∧
    ‖fderiv ℝ (fun y => pulse ε T H F t y v) x -
      leading ε T t • fderiv ℝ (fun y => H t y v) x‖ ≤
      (D + 3*L) * δ * narrow ε T (decayQ + transportB) t x v := by
  have hL' := (Real.exp_pos _).le.trans hL
  have hp : |coefficient ε T F t x v - 0| ≤ L * bracket v ^ (-(0:ℝ)) := by
    rw [neg_zero,Real.rpow_zero,mul_one,sub_zero,
      abs_of_pos (show 0 < coefficient ε T F t x v from Real.exp_pos _)]
    exact (coefficient_le hn).trans hL
  refine ⟨(spatial_differentiable ((hh.smooth t).differentiable (by simp)) v x).mul hc,?_,
    pulse_gradient_sub hh hδ (by norm_num [decayQ,decayP,transportB]) hL' hc hb hd⟩
  simpa only [zero_smul,sub_zero,add_zero] using
    pulse_gradient_sub hh hδ (by norm_num [decayQ,decayP]) hL' hc hp hd

end BoltzmannBlowup.Fluid.UniformPerturb
