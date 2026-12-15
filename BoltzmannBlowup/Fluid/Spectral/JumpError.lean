module

public import BoltzmannBlowup.Fluid.Spectral.FibreCost
public import BoltzmannBlowup.Fluid.LerayMicro.Jump

/-!
# Evaluation of the linear transport term using the rate

For Remark 4 after `sec:conclude`, `jump_pair` converts an
apparent singular term to a collision integral of bounded local
mass. The estimate `nonlinear_error` justifies replacing both
factors of the quadratic correction by their five-mode projections.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy (Pair fluct rate)
open LerayEntropy.Leading (Fiber)
open Energy (SquareBound collisionVolume)
open Averaging (ST)

variable {ε t : ℝ} {F : Gas} {x : Vel} {H : Vel → ℝ} {J : Pair → ℝ}

private theorem fluct_bound (h : Fiber ε F t x) :
    SquareBound volume (fluct ε F t x) (size volume (fluct ε F t x) ^ 2) := by
  have hm : Measurable (fluct ε F t x) :=
    (h.meas.sqrt.sub continuous_sqrtM.measurable).div_const _
  rw [size_sq]
  exact SquareBound.of_int hm h.phase.integrable_sq

/-- Quadratic collision difference paired with a two-particle observable. -/
def nonlinear (J : Pair → ℝ) (H : Vel → ℝ) :=
  ∫ p, Energy.jump H H p * J p ∂collisionVolume

/-- The collision contribution to a rescaled linear transport moment. -/
def collisionFlux (J : Pair → ℝ) (ε : ℝ) (F : Gas) (z : ST) :=
  (∫ p, rate ε F z.1 z.2 p * J p ∂collisionVolume) - nonlinear J (fluct ε F z.1 z.2)

/-- Exact formula for the linearised jump tested against an arbitrary L² function. -/
theorem jump_pair (h : Fiber ε F t x) (hj : MemLp J 2 collisionVolume) :
    (∫ p, jump (fluct ε F t x) p * J p ∂collisionVolume) =
      ε * collisionFlux J ε F (t,x) := by
  have hh := fluct_bound h
  have hi : Integrable (fun p => rate ε F t x p * J p) collisionVolume :=
    h.collision.integrable_mul hj
  have hk : Integrable (fun p => Energy.jump (fluct ε F t x) (fluct ε F t x) p * J p)
      collisionVolume := (hh.difference hh).memLp.integrable_mul hj
  simp only [collisionFlux,nonlinear]
  rw [← integral_sub hi hk,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [LerayMicro.jump_eq h.pos h.nonneg] with p hp
  rw [hp,mul_assoc,sub_mul]

private theorem self_size (hh : SquareBound volume H (size volume H ^ 2)) :
    size collisionVolume (Energy.jump H H) ≤ 2 * size volume H ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [size_sq]
  exact (hh.difference hh).le.trans_eq (by ring)

/-- A fixed test on the collision variables produces a multiple
of the local budget after subtraction of the quadratic jump. -/
theorem collisionFlux_le (h : Fiber ε F t x) (hj : MemLp J 2 collisionVolume) :
    |collisionFlux J ε F (t,x)| ≤ 2 * size collisionVolume J * localBudget ε F (t,x) := by
  have hh := fluct_bound h
  have hn := size_nonneg collisionVolume J
  let r := size collisionVolume (rate ε F t x)
  have hr : r ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  refine (abs_sub ..).trans ((add_le_add (pair_le h.collision hj)
    (pair_le (hh.difference hh).memLp hj)).trans ?_)
  rw [← add_mul]
  unfold localBudget
  dsimp only
  rw [mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right (by unfold r at hr; linarith only [hr,self_size hh]) hn

private theorem projected_bound (hh : SquareBound volume H (size volume H ^ 2)) :
    SquareBound volume (P H) (size volume H ^ 2) :=
  ⟨(P_continuous H).measurable,(P_memLp H).integrable_sq,
    (P_contraction hh.memLp).trans hh.le⟩

private theorem mixed_size (hh : SquareBound volume H (size volume H ^ 2)) :
    size collisionVolume (Energy.jump (H - P H) (H + P H)) ≤
      4 * (size volume H * size volume (H - P H)) := by
  have hp := projected_bound hh
  have hd : SquareBound volume (H - P H) (size volume (H - P H) ^ 2) := by
    rw [size_sq]
    exact SquareBound.of_int (hh.sub hp).meas (hh.sub hp).int
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num)
    (mul_nonneg (size_nonneg ..) (size_nonneg ..)))
  rw [size_sq]
  exact (hd.difference (hh.add hp)).le.trans_eq (by ring)

/-- Difference of the nonlinear moments is controlled by the microscopic residual. -/
theorem nonlinear_error (W : Vel → ℝ) (h : Fiber ε F t x) (hj : MemLp J 2 collisionVolume) :
    |nonlinear J (fluct ε F t x) - nonlinear J (P (fluct ε F t x))| ≤
      4 * size collisionVolume J * localError W ε F (t,x) := by
  let H := fluct ε F t x
  have hh := fluct_bound h
  have hp := projected_bound hh
  have he : nonlinear J H - nonlinear J (P H) =
      ∫ p, Energy.jump (H - P H) (H + P H) p * J p ∂collisionVolume := by
    unfold nonlinear
    rw [← integral_sub (f := fun p => Energy.jump H H p * J p)
      (g := fun p => Energy.jump (P H) (P H) p * J p) ((hh.difference hh).memLp.integrable_mul hj)
      ((hp.difference hp).memLp.integrable_mul hj)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Energy.jump,Energy.symTensor,Pi.sub_apply,Pi.add_apply]
    ring
  have hb : MemLp (Energy.jump (H - P H) (H + P H)) 2 collisionVolume :=
    ((hh.sub hp).difference (hh.add hp)).memLp
  rw [show nonlinear J (fluct ε F t x) - nonlinear J (P (fluct ε F t x)) = _ from he]
  refine (pair_le hb hj).trans ?_
  rw [mul_right_comm 4]
  exact mul_le_mul_of_nonneg_right
    ((mixed_size hh).trans (mul_le_mul_of_nonneg_left (microscopic_cost W h.pos.le F (t,x))
      (by norm_num))) (size_nonneg ..)

end BoltzmannBlowup.Fluid.Spectral
