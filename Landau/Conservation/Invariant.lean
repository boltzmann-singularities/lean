module

public import Landau.Basic
public import Landau.Conservation.Coordinates

/-!
# The collision invariants

Section 4.1, test functions for (1.1) (`eq:Landau`). We use the five
polynomials 1, vᵢ, and ‖v‖². The Hessian of each is a scalar `curvature`
times the identity and the same scalar multiplies the relative velocity
in the difference of the gradients. These two facts give the pointwise
cancellation in the symmetrised weak equation.
-/

@[expose] public section
noncomputable section

namespace Landau.Conservation

/-- The real-valued collision invariants tested in Theorem 1. -/
inductive Invariant where
  /-- The constant polynomial for mass. -/
  | mass
  /-- An individual momentum coordinate. -/
  | coordinate (i : Fin 3)
  /-- Squared velocity for kinetic energy. -/
  | energy

namespace Invariant

/-- Evaluate the test polynomial on a velocity. -/
def test (p : Invariant) (v : Vel) : ℝ :=
  match p with
  | .mass => 1
  | .coordinate i => v i
  | .energy => ‖v‖ ^ 2

/-- The i-th gradient coordinate of a test. -/
def grad (p : Invariant) (i : Fin 3) (v : Vel) : ℝ :=
  match p with
  | .mass => 0
  | .coordinate j => if j = i then 1 else 0
  | .energy => 2 * v i

/-- The scalar multiplying the identity in the velocity Hessian. -/
def curvature (p : Invariant) : ℝ :=
  match p with
  | .mass => 0
  | .coordinate _ => 0
  | .energy => 2

/-- The test polynomial is continuous. -/
theorem continuous_test (p : Invariant) : Continuous p.test := by
  cases p with
  | mass => exact continuous_const
  | coordinate i => exact PiLp.continuous_apply _ _ _
  | energy => exact continuous_norm.pow 2

/-- Continuity of the first derivatives. -/
theorem continuous_grad (p : Invariant) (i : Fin 3) : Continuous (p.grad i) := by
  cases p with
  | mass => exact continuous_const
  | coordinate j => exact continuous_const
  | energy => exact continuous_const.mul (PiLp.continuous_apply _ _ i)

/-- All tests are dominated by the mass-plus-energy weight. -/
theorem abs_test_le (p : Invariant) (v : Vel) : |p.test v| ≤ bracket v ^ 2 := by
  rw [bracket_sq]
  cases p with
  | mass => simpa only [test, abs_one] using le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg ‖v‖)
  | coordinate i =>
    have hi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    exact hi.trans (by nlinarith [sq_nonneg (‖v‖ - 1)])
  | energy =>
    rw [test, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left zero_le_one

/-- A common quadratic weight also controls all test gradients. -/
theorem abs_grad_le (p : Invariant) (i : Fin 3) (v : Vel) : |p.grad i v| ≤ bracket v ^ 2 := by
  rw [bracket_sq]
  cases p with
  | mass => simp [grad]; positivity
  | coordinate j =>
    by_cases hij : j = i <;> simp [grad, hij]
    positivity
  | energy =>
    have hi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    rw [grad, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (‖v‖ - 1)]

/-- The first coordinate derivatives of the collision invariants. -/
theorem hasPartial_test (p : Invariant) (i : Fin 3) (v : Vel) :
    HasPartial i v p.test (p.grad i v) := by
  cases p with
  | mass => exact HasPartial.const i v 1
  | coordinate j => exact hasPartial_coord i j v
  | energy => exact hasPartial_norm_sq i v

/-- The test Hessian is diagonal with the same scalar in every direction. -/
theorem hasPartial_grad (p : Invariant) (i j : Fin 3) (v : Vel) :
    HasPartial i v (p.grad j) (if j = i then p.curvature else 0) := by
  cases p with
  | mass =>
    simp only [curvature, ite_self]
    exact HasPartial.const i v 0
  | coordinate k =>
    simp only [curvature, ite_self]
    exact HasPartial.const i v (if k = j then 1 else 0)
  | energy =>
    refine ((hasPartial_coord i j v).const_mul 2).congr ?_
    simp [curvature, mul_ite]

/-- The difference of gradients equals the scalar Hessian applied to the
relative velocity. -/
theorem grad_sub (p : Invariant) (i : Fin 3) (v w : Vel) :
    p.grad i v - p.grad i w = p.curvature * (v - w) i := by
  cases p <;> simp [grad, curvature, mul_sub]

end Invariant
end Landau.Conservation
