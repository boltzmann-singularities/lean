module

public import BoltzmannBlowup.Fluid.LerayEntropy.Modes

/-!
# Fourth and sixth Gaussian moments of the transport modes

The contractions of the traceless stress and the thermal flux polynomials
determine the dual Dirichlet constants of Remark 4 in `sec:conclude`. We
use integration by parts for the standard Gaussian measure in velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Expansion

private theorem derivative_inner (a v : Vel) :
    fderiv ℝ (fun w => ⟪w, a⟫) v = innerSL ℝ a := by
  simp_rw [real_inner_comm a]
  exact (innerSL ℝ a).fderiv

private theorem derivative_cubic (a b c d v : Vel) :
    fderiv ℝ (cubic a b c) v d =
      ⟪a,d⟫ * (⟪v,b⟫ * ⟪v,c⟫) + ⟪b,d⟫ * (⟪v,a⟫ * ⟪v,c⟫) +
        ⟪c,d⟫ * (⟪v,a⟫ * ⟪v,b⟫) := by
  have hi (x : Vel) := (temperate_inner_right x).1.differentiable (by simp) v
  unfold cubic
  rw [fderiv_fun_mul (show DifferentiableAt ℝ (fun w : Vel => ⟪w,a⟫ * ⟪w,b⟫) v from
    (hi a).mul (hi b)) (hi c),fderiv_fun_mul (hi a) (hi b)]
  simp only [derivative_inner,add_apply,smul_apply,smul_eq_mul, innerSL_apply_apply]
  ring

/-- Wick contraction of the full fourth-order tensor. -/
theorem gaussian_four_tensor (a b c d : Vel) :
    Gaussian (fun v => ⟪v,a⟫ * ⟪v,b⟫ * ⟪v,c⟫ * ⟪v,d⟫)
      (⟪a,d⟫ * ⟪b,c⟫ + ⟪b,d⟫ * ⟪a,c⟫ + ⟪c,d⟫ * ⟪a,b⟫) := by
  have hf := temperate_cubic a b c
  refine ⟨integrable_mul_M (hf.mul (temperate_inner_right d)), ?_⟩
  change (∫ v, cubic a b c v * ⟪v,d⟫ * M v) = _
  rw [integral_mul_inner_mul_M hf d]
  · simp_rw [derivative_cubic]
    exact ((((gaussian_pair b c).scale ⟪a,d⟫).add ((gaussian_pair a c).scale ⟪b,d⟫)).add
      ((gaussian_pair a b).scale ⟪c,d⟫)).integral
  · simp_rw [derivative_cubic]
    have ht (x y : Vel) (r : ℝ) :=
      (Function.HasTemperateGrowth.const r).mul
        ((temperate_inner_right x).mul (temperate_inner_right y))
    exact ((ht b c _).add (ht a c _)).add (ht a b _)

/-- The covariance of the stress acts by twice the traceless symmetric projection. -/
theorem gaussian_stress_pair (a b c d : Vel) :
    Gaussian (fun v => stress a b v * stress c d v)
      (⟪a,c⟫ * ⟪b,d⟫ + ⟪a,d⟫ * ⟪b,c⟫ - 2/3 * ⟪a,b⟫ * ⟪c,d⟫) := by
  refine (((gaussian_four_tensor a b c d).sub ((gaussian_energy_pair c d).scale
    (⟪a,b⟫ / 3))).sub ((gaussian_energy_stress a b).scale (⟪c,d⟫ / 3))).congr ?_ ?_
  · intro v
    unfold stress
    ring
  · ring

private theorem derivative_fifth (a b v : Vel) :
    fderiv ℝ (fun w : Vel => ‖w‖ ^ 2 * ‖w‖ ^ 2 * ⟪w,a⟫) v b =
      4 * (‖v‖ ^ 2 * ⟪v,a⟫ * ⟪v,b⟫) + ⟪a,b⟫ * (‖v‖ ^ 2 * ‖v‖ ^ 2) := by
  have hd := (Function.hasTemperateGrowth_norm_sq Vel).1.differentiable (by simp) v
  have he : DifferentiableAt ℝ (fun w : Vel => ‖w‖ ^ 2 * ‖w‖ ^ 2) v := hd.mul hd
  rw [fderiv_fun_mul he ((temperate_inner_right a).1.differentiable (by simp) v),
    fderiv_fun_mul hd hd, derivative_inner]
  simp only [add_apply,smul_apply,smul_eq_mul, innerSL_apply_apply, fderiv_norm_sq_apply,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- Sixth-order contraction with two powers of the kinetic energy. -/
theorem gaussian_six_tensor (a b : Vel) :
    Gaussian (fun v => ‖v‖ ^ 2 * ‖v‖ ^ 2 * ⟪v,a⟫ * ⟪v,b⟫) (35 * ⟪a,b⟫) := by
  have he := Function.hasTemperateGrowth_norm_sq Vel
  have hf : Function.HasTemperateGrowth (fun w : Vel => ‖w‖ ^ 2 * ‖w‖ ^ 2 * ⟪w,a⟫) :=
    (he.mul he).mul (temperate_inner_right a)
  refine ⟨integrable_mul_M (hf.mul (temperate_inner_right b)), ?_⟩
  rw [integral_mul_inner_mul_M hf b]
  · simp_rw [derivative_fifth]
    rw [(((gaussian_energy_pair a b).scale 4).add (gaussian_fourth.scale ⟪a,b⟫)).integral]
    ring
  · simp_rw [derivative_fifth]
    exact ((Function.HasTemperateGrowth.const _).mul
      ((he.mul (temperate_inner_right a)).mul (temperate_inner_right b))).add
      ((Function.HasTemperateGrowth.const _).mul (he.mul he))

/-- Isotropic covariance of the heat flux modes. -/
theorem gaussian_heat_pair (a b : Vel) :
    Gaussian (fun v => heat a v * heat b v) (5/2 * ⟪a,b⟫) := by
  refine ((((gaussian_six_tensor a b).sub ((gaussian_energy_pair a b).scale 10)).add
    ((gaussian_pair a b).scale 25)).scale (1/4)).congr ?_ ?_
  · intro v
    unfold heat C
    ring
  · ring

/-- Orthogonality between the even and odd transport modes. -/
theorem gaussian_stress_heat (a b c : Vel) :
    Gaussian (fun v => stress a b v * heat c v) 0 := by
  refine gaussian_odd ((temperate_stress _ _).mul (temperate_heat _)) ?_
  intro v
  simp only [stress,heat,C,norm_neg,inner_neg_left]
  ring

end BoltzmannBlowup.Fluid.LerayEntropy
