module

public import BoltzmannBlowup.Fluid.HeatExpansion.Moments

/-!
# The mass, momentum and energy fluxes of the first correction

We check the moments in §2 (`sec:regular`, `eq:approx`) directly in
the Gaussian measure. In `first_mass_flux` and `first_energy_flux`
only the odd part contributes. The complementary even part supplies
the full stress in `first_momentum_flux`. Each Gaussian identity
includes absolute integrability.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile.Point

open Expansion

variable (P : Point)

/-- The thermal vector whose divergence is minus the temperature time derivative. -/
def drift : Vel := WithLp.toLp 2 fun i => P.jet.theta * P.jet.u i - 3 * P.jet.dTheta i

private def odd (v : Vel) := (C v - 1) * ⟪v,P.drift⟫

private def even (v : Vel) := P.first v - P.odd v

private theorem drift_inner (v : Vel) :
    ⟪v,P.drift⟫ = P.jet.theta * ⟪v,P.jet.u⟫ - 3 * form P.jet.dTheta v := by
  simp only [← form_eq_inner,drift,form,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem even_eq (v : Vel) :
    P.even v = ⟪v,P.jet.u⟫ ^ 2 / 2 - ‖P.jet.u‖ ^ 2 / 2 + P.jet.p -
      2 * quad P.jet.du v + P.jet.theta ^ 2 / 2 * factor v := by
  rw [even,odd,drift_inner]
  unfold first Jet.first Jet.zeroth lead Jet.core factor
  ring

private theorem even_neg (v : Vel) : P.even (-v) = P.even v := by
  simp only [even_eq,factor_eq,norm_neg,inner_neg_left,neg_sq]
  have he (i) : form (P.jet.du i) (-v) = -form (P.jet.du i) v := by
    simp [form,Finset.sum_neg_distrib]
  simp [quad,he]

private theorem odd_neg (v : Vel) : P.odd (-v) = -P.odd v := by
  simp [odd,C]

private theorem odd_growth : Function.HasTemperateGrowth P.odd :=
  (temperate_C.sub (Function.HasTemperateGrowth.const _)).mul
    (temperate_inner_right P.drift)

variable {P}

private theorem even_growth (h : P.Compatible) : Function.HasTemperateGrowth P.even :=
  h.first_growth.sub P.odd_growth

private theorem odd_linear (h : P.Compatible) (i : Idx) :
    Gaussian (fun v => P.even v * v i) 0 := by
  refine gaussian_odd ((even_growth h).mul (temperate_coord i)) fun v => ?_
  rw [even_neg]
  exact mul_neg _ _

private theorem odd_energy (h : P.Compatible) (i : Idx) :
    Gaussian (fun v => P.even v * v i * (‖v‖ ^ 2 / 2)) 0 := by
  have hf := ((even_growth h).mul (temperate_coord i)).mul
    ((Function.hasTemperateGrowth_norm_sq Vel).mul (Function.HasTemperateGrowth.const
      (2:ℝ)⁻¹))
  simp only [div_eq_mul_inv]
  refine gaussian_odd hf fun v => ?_
  simp [even_neg]

private theorem odd_pair (P : Point) (i j : Idx) :
    Gaussian (fun v => P.odd v * v i * v j) 0 := by
  refine gaussian_odd ((P.odd_growth.mul (temperate_coord i)).mul (temperate_coord j))
    fun v => ?_
  simp [odd_neg]

/-- Thermal transport and heat conduction supply the mass flux. -/
theorem first_mass_flux (h : P.Compatible) (i : Idx) :
    Gaussian (fun v => P.first v * v i) (-P.jet.theta * P.jet.u i + 3 * P.jet.dTheta i) := by
  refine ((odd_linear h i).add (gaussian_mass_flux P.drift (axis i))).congr ?_ ?_
  · intro v
    rw [inner_axis]
    unfold even odd
    ring
  · rw [inner_axis]
    change 0 + -(P.jet.theta * P.jet.u i - 3 * P.jet.dTheta i) = _
    ring

/-- No kinetic energy is transported by the first correction. -/
theorem first_energy_flux (h : P.Compatible) (i : Idx) :
    Gaussian (fun v => P.first v * v i * (‖v‖ ^ 2 / 2)) 0 := by
  refine ((odd_energy h i).add (gaussian_energy_flux P.drift (axis i))).congr ?_ (by ring)
  intro v
  rw [inner_axis]
  unfold even odd
  ring

/-- The momentum flux consists of convection, pressure and the viscosity-two stress. -/
theorem first_momentum_flux (h : P.Compatible) (i j : Idx) :
    Gaussian (fun v => P.first v * v i * v j)
      (P.jet.u i * P.jet.u j + P.jet.p * (if i = j then 1 else 0) -
        2 * (P.jet.du i j + P.jet.du j i)) := by
  have hc := (((gaussian_tensor P.jet.u i j).add
    ((gaussian_pair (axis i) (axis j)).scale P.jet.p)).sub
    ((gaussian_matrix h.velocity.div i j).scale 2)).add
      ((gaussian_factor (axis i) (axis j)).scale (P.jet.theta ^ 2 / 2))
  refine (hc.add (P.odd_pair i j)).congr ?_ ?_
  · intro v
    have he : P.first v = P.even v + P.odd v := (sub_add_cancel _ _).symm
    simp only [inner_axis,he,even_eq]
    ring
  · rw [inner_axial]
    ring

end BoltzmannBlowup.Fluid.Thermal.Profile.Point
