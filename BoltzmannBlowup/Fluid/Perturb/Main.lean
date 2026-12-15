module

public import BoltzmannBlowup.Fluid.Perturb.Pulse
public import BoltzmannBlowup.Fluid.Perturb.Remainder

/-!
# Spatial estimates up to the focus

We finish the estimates in `eq:control` and `eq:error` by passing
from bounds on finite increments to bounds on the derivatives of
the classical gas. The only input from the fast-flight argument is
the scalar bound on the integral of the excess density.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B c δ b : ℝ} {H F : Gas} {G : ℝ → Gas} {d : Bool}

/-- Full first spatial derivative estimates on the focusing interval. -/
theorem output (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hB : 0 < B) (hδ : 0 ≤ δ) (hG : Regular.RegularFamily ε U G)
    (ha : b ∈ Regular.parameters ε) (hH : Pulse.Bounds ε T δ d H)
    (hF : Perturbation ε T U B c δ d (G b) H F)
    (hr : Classical.Regularity ε T F) (he : Attenuation ε T F) :
    Output ε T (G b) H F := by
  obtain ⟨C,hC⟩ := kernel hε hT.le hU'
  obtain ⟨K,hK⟩ := kernel_bounds hε hT.le hU'
  obtain ⟨A,hA⟩ := solution_bound hG ha hT.le hU hδ hB hH hF hC
  obtain ⟨L,hL⟩ := hA.terms hC
  obtain ⟨D,hD,hd⟩ := action_derivative hε hB.le hT hU hF.toSolution hr hL
  obtain ⟨hap,hp,herr⟩ := pulse_estimates hH hδ hF hU hD hd he
  obtain ⟨_,_,_,hR⟩ := remainder_data hG ha hF hδ hC hK hA
  obtain ⟨J,hJ,hj⟩ := hR.lipschitz hF hT.le (hT.le.trans hU)
  have hsub (t) (ht : t ∈ Ico 0 T) : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hU⟩
  refine ⟨⟨fun t ht x v => ⟨?_,hap t ht x v⟩,
    ⟨257*A,mul_pos (by norm_num) (hB.trans_le hA.ge), fun i t ht x v => ?_⟩⟩,hp,
    ⟨J,hJ,fun i t ht x v => ?_⟩,herr⟩
  · exact spatial_differentiable ((hr.phase t ht).differentiable (by simp)) v x
  · exact (abs_axis_le _ _).trans (hA.derivative (hsub t ht) x v)
  · refine (abs_axis_le _ _).trans
      (norm_fderiv_le_of_lip' ℝ (mul_nonneg hJ.le (tail_pos _).le) ?_)
    refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hj t (hsub t ht) x y v

end BoltzmannBlowup.Fluid.Perturb
