module

public import BoltzmannBlowup.Fluid.HeatExpansion.Equation
public import BoltzmannBlowup.Fluid.LerayEntropy.Wick

/-!
# Gaussian contractions for the heat-dependent first correction

The leading and next Maxwellian coefficients in §2 (`sec:regular`)
use Gaussian moments up through degree six. The cancellations below
give the thermal mass and energy fluxes and the two transposed
terms in the viscous stress. We reuse the Gaussian integration by
parts identities for the same modes in the Leray limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion
open LerayEntropy (gaussian_four_tensor gaussian_six_tensor)

/-- The neutral thermal coefficient has zero covariance against a velocity pair. -/
theorem gaussian_factor (a b : Vel) :
    Gaussian (fun v => factor v * ⟪v,a⟫ * ⟪v,b⟫) 0 := by
  have h := (((gaussian_six_tensor a b).sub ((gaussian_energy_pair a b).scale 14)).add
    ((gaussian_pair a b).scale 35)).scale (1/4)
  refine h.congr (fun v => ?_) (by ring)
  rw [factor_eq]
  ring

/-- Linear thermal part of the mass flux. -/
theorem gaussian_mass_flux (a b : Vel) :
    Gaussian (fun v => (C v - 1) * ⟪v,a⟫ * ⟪v,b⟫) (-⟪a,b⟫) := by
  refine (((gaussian_energy_pair a b).sub ((gaussian_pair a b).scale 7)).scale
    (1/2)).congr (fun v => ?_) (by ring)
  unfold C
  ring

/-- The same polynomial carries no energy flux. -/
theorem gaussian_energy_flux (a b : Vel) :
    Gaussian (fun v => (C v - 1) * ⟪v,a⟫ * ⟪v,b⟫ * (‖v‖ ^ 2 / 2)) 0 := by
  refine (((gaussian_six_tensor a b).sub ((gaussian_energy_pair a b).scale 7)).scale
    (1/4)).congr (fun v => ?_) (by ring)
  unfold C
  ring

/-- The constant part of the Maxwellian expansion subtracts the isotropic contribution
from the second velocity tensor. -/
theorem gaussian_tensor (u : Vel) (i j : Idx) :
    Gaussian (fun v => (⟪v,u⟫ ^ 2 / 2 - ‖u‖ ^ 2 / 2) * v i * v j) (u i * u j) := by
  have h := ((gaussian_four_tensor u u (axis i) (axis j)).sub
    ((gaussian_pair (axis i) (axis j)).scale (‖u‖ ^ 2))).scale (1/2)
  refine h.congr (fun v => ?_) ?_
  · simp only [inner_axis]
    ring
  · simp only [inner_axis,real_inner_self_eq_norm_sq]
    ring

/-- The Gaussian contraction of a trace-free quadratic term is the sum of the two
off-diagonal derivatives, with both diagonal contributions retained. -/
theorem gaussian_matrix {A : Table} (hA : ∑ k, A k k = 0) (i j : Idx) :
    Gaussian (fun v => quad A v * v i * v j) (A i j + A j i) := by
  have h := Mean.sum Finset.univ fun k : Idx => fun _ => Mean.sum Finset.univ
    fun l : Idx => fun _ =>
      (gaussian_four_tensor (axis k) (axis l) (axis i) (axis j)).scale (A k l)
  refine h.congr (fun v => ?_) ?_
  · simp only [quad,form,inner_axis,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · simp [mul_add,Finset.sum_add_distrib,inner_axial,mul_ite,Finset.sum_ite_irrel,hA,add_comm]

end BoltzmannBlowup.Fluid.Thermal.Profile
