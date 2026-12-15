module

public import BoltzmannBlowup.Fluid.Spectral.Rigidity
public import BoltzmannBlowup.Fluid.LerayEntropy.Modes

/-!
# Collision invariants as weighted velocity tests

For the limiting balance of Remark 4 after `sec:conclude`,
`CollisionMode` combines an additive collision law with polynomial
growth of the test and its derivatives. The projected polynomial
`CollisionMode.projected` gives a second invariant for the cancellation
of source terms. The products used there are square integrable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy (Pair)
open Energy (afterPair before_preserving collisionVolume)
open Expansion (temperate_coord memLp_sqrtM_mul memLp_sqrtM)

/-- An unweighted velocity test with temperate growth conserved by every collision. -/
structure CollisionMode (W : Vel → ℝ) : Prop where
  /-- Growth allowing arbitrary Gaussian moments. -/
  growth : Function.HasTemperateGrowth W
  /-- Additivity under the pair collision law. -/
  law : ∀ p : Pair, W (afterPair p).1 + W (afterPair p).2 = W p.1 + W p.2.1

/-- Removing the Maxwellian factor leaves a polynomial in the five modes. -/
theorem relative_P (H : Vel → ℝ) (v : Vel) :
    relative (P H) v = ∑ i : Fin 5, (∫ w, basis i w * H w) * mode i v := by
  rw [relative,div_eq_iff (sqrtM_pos v).ne',Finset.sum_mul,P]
  exact Finset.sum_congr rfl fun i _ => by rw [basis_eq i v,mul_assoc]

/-- Restoring the positive Gaussian weight recovers the original function. -/
theorem sqrtM_relative (H : Vel → ℝ) (v : Vel) : sqrtM v * relative H v = H v :=
  mul_div_cancel₀ _ (sqrtM_pos _).ne'

namespace CollisionMode

/-- Momentum components are collision invariants. -/
theorem coord (i : Fin 3) : CollisionMode (fun v : Vel => v i) :=
  ⟨temperate_coord i,fun p => congrArg (fun z : Vel => z i)
    (collision_momentum p.1 p.2.1 p.2.2.val)⟩

/-- The constant mass mode. -/
theorem one : CollisionMode (fun _ : Vel => (1:ℝ)) :=
  ⟨Function.HasTemperateGrowth.const _,fun _ => rfl⟩

/-- Kinetic energy is conserved. -/
theorem energy : CollisionMode (fun v : Vel => ‖v‖ ^ 2) :=
  ⟨Function.hasTemperateGrowth_norm_sq _,fun p =>
    collision_energy _ _ _ (norm_eq_of_mem_sphere p.2.2)⟩

/-- Energy divided by three is the pressure observable. -/
theorem pressure : CollisionMode (fun v : Vel => ‖v‖ ^ 2 / 3) := by
  constructor
  · simp only [div_eq_mul_inv]
    exact energy.growth.mul (Function.HasTemperateGrowth.const _)
  · intro p
    rw [← add_div,← add_div,energy.law]

/-- Every polynomial member of the orthonormal family obeys the collision law. -/
theorem basic (i : Fin 5) : CollisionMode (mode i) := by
  refine ⟨?_,mode_collision i⟩
  fin_cases i
  · exact one.growth
  · exact (coord 0).growth
  · exact (coord 1).growth
  · exact (coord 2).growth
  · exact temperate_heat

/-- Every macroscopic projection is a collision invariant after division
by the square root of the Maxwellian. -/
theorem projected (H : Vel → ℝ) : CollisionMode (relative (P H)) := by
  constructor
  · rw [show relative (P H) = _ from funext (relative_P H)]
    exact Function.HasTemperateGrowth.sum fun i _ =>
      (Function.HasTemperateGrowth.const _).mul (basic i).growth
  · intro p
    simp only [relative_P,← Finset.sum_add_distrib,← mul_add,mode_collision]

variable {W : Vel → ℝ} (hW : CollisionMode W)
include hW

/-- Multiplication by the test preserves square integrability for a projection. -/
theorem mul_projection (H : Vel → ℝ) : MemLp (fun v => W v * P H v) 2 volume := by
  convert memLp_sqrtM_mul (hW.growth.mul (projected H).growth) using 1
  ext v
  simp only [Pi.mul_apply,mul_left_comm (sqrtM v),sqrtM_relative]

/-- The two-particle test for the zeroth order source term. -/
theorem base_memLp :
    MemLp (fun p : Pair => W p.1 * sqrtM p.1 * sqrtM p.2.1) 2 collisionVolume := by
  have h : MemLp (fun v => W v * sqrtM v) 2 volume := by
    simpa only [mul_comm (sqrtM _)] using memLp_sqrtM_mul hW.growth
  exact (tensor_memLp h memLp_sqrtM).comp_measurePreserving before_preserving

/-- The two-particle test involving the macroscopic projection. -/
theorem P_memLp (H : Vel → ℝ) :
    MemLp (fun p : Pair => W p.1 * (P H p.1 * sqrtM p.2.1 + sqrtM p.1 * P H p.2.1))
      2 collisionVolume := by
  have h : MemLp (fun v => W v * sqrtM v) 2 volume := by
    simpa only [mul_comm (sqrtM _)] using memLp_sqrtM_mul hW.growth
  simp only [mul_add,← mul_assoc]
  exact ((tensor_memLp (hW.mul_projection H) memLp_sqrtM).add
    (tensor_memLp h (Spectral.P_memLp H))).comp_measurePreserving before_preserving

end CollisionMode

end BoltzmannBlowup.Fluid.Spectral
