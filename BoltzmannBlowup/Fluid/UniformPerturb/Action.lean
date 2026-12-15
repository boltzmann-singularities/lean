module

public import BoltzmannBlowup.Fluid.UniformPerturb.Terms
public import BoltzmannBlowup.Fluid.Mild.Attenuation

/-!
# The gradient of the absorption action along characteristics

An integrable majorant on a single flight bounds the derivative of
the integrated density in `eq:split`. We first use a common majorant
in time, keeping the integral up to the actual flight endpoint.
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

/-- The absorption integral is absolutely convergent even for flights
crossing the exceptional time. -/
theorem flight_integrable (hε : 0 < ε) (hB : 0 ≤ B) (hk : KernelBounds ε T U C)
    (hf : Solution ε T U B F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    IntegrableOn (fun s => rho F s (freeX ε (s-t) x v)) (Icc 0 t) := by
  have hi := ((hk.density_source hε hB hf.weighted).integrable ε (freeX ε (-t) x v) v).mono_set
    (Icc_subset_Icc le_rfl ht.2)
  simpa only [sub_eq_add_neg,freeX_add] using hi

/-- A local Lipschitz majorant on the density yields the corresponding
estimate after integrating over the free characteristic. -/
theorem action_increment (hε : 0 < ε) (hB : 0 ≤ B) (hk : KernelBounds ε T U C)
    (hf : Solution ε T U B F) {t : ℝ} (ht : t ∈ Icc 0 U) {x y v : Vel}
    {g : ℝ → ℝ} (hg : IntegralBound (volume.restrict (Icc 0 t)) g A)
    (hd : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      |rho F s (freeX ε (s-t) y v) - rho F s (freeX ε (s-t) x v)| ≤ g s * ‖y-x‖) :
    |action ε F t y v - action ε F t x v| ≤ A * ‖y-x‖ := by
  rw [action,action,← integral_sub (flight_integrable hε hB hk hf ht y v)
    (flight_integrable hε hB hk hf ht x v),mul_comm A]
  refine ((hg.const_mul (norm_nonneg _)).mono_ae ?_).abs_le
  filter_upwards [hd] with s hs
  exact hs.trans ((mul_comm ..).le.trans (le_abs_self _))

/-- Retain the time factor before integrating the Lipschitz estimate over
all possible lengths of a flight. -/
theorem action_gradient (hε : 0 < ε) (hB : 0 ≤ B) (hk : KernelBounds ε T U C)
    (hf : Solution ε T U B F) (hs : Terms T U A F) {t : ℝ} (ht : t ∈ Icc 0 U)
    (x v : Vel) :
    ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ A * ∫ s in Icc 0 t, timeWeight T s := by
  have hw := (IntegralBound.of_nonneg (timeWeight_nonneg T)
    (integrableOn_timeWeight T 0 t) le_rfl).const_mul hs.pos.le
  refine norm_fderiv_le_of_lip' ℝ hw.nonneg ?_
  refine .of_forall fun y => ?_
  rw [Real.norm_eq_abs]
  refine action_increment hε hB hk hf ht hw ?_
  filter_upwards [ae_regularTimes T t] with s hu
  have hb := hs.density s ⟨Icc_subset_Icc le_rfl ht.2 hu.1,hu.2⟩
    (freeX ε (s-t) y v) (freeX ε (s-t) x v)
  rwa [freeX,freeX,add_sub_add_right_eq_sub,norm_sub_rev] at hb

/-- One bound on the derivative of the absorption action for any
classical solution in the family. -/
theorem Family.action_gradient (h : Family ε T U B D G) {J : ℝ} (hJ : 0 < J) :
    ∃ L > (0:ℝ), ∀ {F}, Solution ε T U B F → Classical.Regularity ε T F →
      Terms T U J F → ∀ t ∈ Ico 0 T, ∀ x v,
        DifferentiableAt ℝ (fun y => action ε F t y v) x ∧
        ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ L := by
  obtain ⟨K,hK,hk⟩ := timeWeight_uniform
  obtain ⟨_,hκ⟩ := kernel_bounds h.knudsen h.focus.le h.upper
  have hT := h.focus
  refine ⟨J*(T+K),by positivity,?_⟩
  intro F hf hr hs
  obtain ⟨_,_,hd⟩ := Perturb.action_derivative h.knudsen h.radius.le hT h.reach hf hr hs
  intro t ht x v
  have hu : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans h.reach⟩
  refine ⟨(hd _ ht x v).1,(UniformPerturb.action_gradient h.knudsen h.radius.le hκ
    hf hs hu x v).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hk T 0 t ht.1).abs_le).trans ?_) hJ.le
  rw [sub_zero]
  exact add_le_add_left ht.2.le _

end BoltzmannBlowup.Fluid.UniformPerturb
