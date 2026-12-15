module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Mixed

/-!
# Spatial L² cost in the original velocity coordinates

In §3.3, between `eq:pulse` and `eq:free`, the displayed integral
uses the unnormalized z-variable. We give the exact change of variables
from the normalized velocity estimate, including integrability in both
spaces and the factor from the velocity observable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

/-- The product differentiated in the display of §3.3. -/
def cutoff (P : Packet) (n : ℕ) (y z : Vel) :=
  (gaussian n y - 1) * P.A (speed n) (y,z)

variable {P : Packet} {n : ℕ} {D : ℝ}

private theorem normalized_gradient (hk : P.K₀ ≤ speed n) (w : Vel) :
    (fun y => dy (remainder P n (speed n) 0) y w) =
      speed n ^ 4 • (fun y => dy (cutoff P n) y (speed n • w)) := by
  have he : (fun y => remainder P n (speed n) 0 y w) =
      fun y => speed n ^ 4 * cutoff P n y (speed n • w) := by
    funext y
    simp only [remainder,zero_smul,add_zero,difference,increment,scaledLift,cutoff]
    ring
  have hx : ContDiff ℝ ∞ (fun y => cutoff P n y (speed n • w)) :=
    (increment_smooth n).mul ((P.A_smooth _ hk).comp
      (show ContDiff ℝ ∞ (fun y : Vel => (y,speed n • w)) by fun_prop))
  funext y
  rw [Pi.smul_apply,dy,he,fderiv_const_mul (hx.differentiable (by simp) y)]
  rfl

private theorem normalized_cost (hk : P.K₀ ≤ speed n) (w : Vel) :
    mixed (dy (remainder P n (speed n) 0)) w =
      speed n ^ 3 * mixed (dy (cutoff P n)) (speed n • w) := by
  have hK : 0 < speed n := sc_pos _ _
  rw [mixed,mixed,normalized_gradient hk]
  erw [eLpNorm_const_smul (speed n ^ 4) (fun y => dy (cutoff P n) y (speed n • w)),
    ENNReal.toReal_mul,
    toReal_eNorm,Real.norm_of_nonneg (by positivity),norm_smul_of_nonneg hK.le]
  ring

/-- The absolute first moment of the L² norm of the gradient is bounded
by the amplitude times the square root of K. -/
theorem Allowance.cutoff_bound (h : Allowance P (speed n) D) :
    (∀ z, MemLp (fun y => dy (cutoff P n) y z) 2 volume) ∧
      Integrable (mixed (dy (cutoff P n))) ∧
      (∫ z, mixed (dy (cutoff P n)) z) ≤
        windowMass * (4 *
          (4 * radius n ^ 2 * speed n ^ 2 * D * Real.sqrt weightMass * Real.sqrt (speed n))) := by
  have hK : 0 < speed n := sc_pos _ _
  have hd := h.nonneg
  have hf := (remainder_sample h.threshold n 0).derivative
  have hb (y w : Vel) : ‖dy (remainder P n (speed n) 0) y w‖ ≤
      4 * radius n ^ 2 * speed n ^ 2 * D * weight (speed n) (speed n • w) y := by
    simpa only [zero_smul,add_zero] using (h.remainder_bounds n 0 y w).2
  obtain ⟨hm,hi,he⟩ := mixed_bound hf hK (by positivity) hb
  refine ⟨fun z => ?_,?_,?_⟩
  · have hm' := (hm ((speed n)⁻¹ • z)).const_smul (speed n ^ 4)⁻¹
    rw [normalized_gradient h.threshold,smul_inv_smul₀ hK.ne',
      inv_smul_smul₀ (by positivity : speed n ^ 4 ≠ 0)] at hm'
    exact hm'
  · refine ((hi.comp_smul (inv_ne_zero hK.ne')).const_mul (speed n ^ 3)⁻¹).congr
      (.of_forall fun z => ?_)
    dsimp only
    rw [normalized_cost h.threshold,smul_inv_smul₀ hK.ne',
      inv_mul_cancel_left₀ (by positivity : speed n ^ 3 ≠ 0)]
  · rw [integral_scale_back hK,← integral_smul]
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun w => ?_))) he
    exact (normalized_cost h.threshold w).symm

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
