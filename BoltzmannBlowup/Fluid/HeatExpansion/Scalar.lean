module

public import BoltzmannBlowup.Fluid.Expansion.Action

/-!
# The scalar fourth-order thermal correction

The heat equation in §2 (`sec:regular`) cancels the trace of the
temperature transport against the time derivative of the leading
mode. We evaluate the remaining scalar polynomial by the collision
operator itself. `linear_radial` gives a preimage that can enter the
energy comparison without differentiating a further correction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion

/-- Coefficient of Θ² added to the first correction, including the printed +Θ². -/
def offset (v : Vel) : ℝ := 5 / 4 - ‖v‖ ^ 2 / 2

/-- Radial part left by the trace of the temperature transport. -/
def radial (v : Vel) : ℝ := (C v - 1) * ‖v‖ ^ 2 / 3 - C v

/-- A collision preimage of the radial part. -/
def inverseRadial (v : Vel) : ℝ := ‖v‖ ^ 2 * ‖v‖ ^ 2 / 2

/-- The extra Θ² term in the first correction is a collision invariant. -/
theorem linear_offset : LinearAction offset (fun _ => 0) :=
  ((linear_const (5 / 4)).add (linear_energy.scale (-1/2))).congr
    (fun _ => by unfold offset; ring) (fun _ => by ring)

/-- Both squared outgoing velocities are affine functions of the direction. -/
theorem speed_pair (v w : Vel) (σ : Direction) :
    ‖postV v w σ.val‖ ^ 2 =
      (‖v‖ ^ 2 + ‖w‖ ^ 2 + ‖v - w‖ * ⟪σ.val, v + w⟫) / 2 ∧
    ‖postW v w σ.val‖ ^ 2 =
      (‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ * ⟪σ.val, v + w⟫) / 2 := by
  obtain ⟨hv,hw⟩ := outgoing_brackets v w σ.val (norm_direction σ)
  simp only [bracket_sq, real_inner_comm σ.val (v + w)] at hv hw
  constructor <;> linarith only [hv,hw]

private def angularValue (v w : Vel) : ℝ :=
  ((‖v‖ ^ 2 + ‖w‖ ^ 2) ^ 2 - ⟪v,w⟫ ^ 2) / 3

private theorem angular_radial (v w : Vel) :
    Angular (postPair inverseRadial v w) (angularValue v w) := by
  have h := (angular_const ((‖v‖ ^ 2 + ‖w‖ ^ 2) ^ 2 / 4)).add
    ((angular_pair (v+w) (v+w)).scale (‖v-w‖ ^ 2 / 4))
  refine h.congr ?_ ?_
  · intro σ
    unfold postPair inverseRadial
    rw [(speed_pair v w σ).1,(speed_pair v w σ).2]
    ring
  · rw [real_inner_self_eq_norm_sq,norm_add_sq_real,norm_sub_sq_real]
    unfold angularValue
    ring

private theorem partner_radial (v : Vel) :
    Gaussian (angularValue v) ((‖v‖ ^ 4 + 5 * ‖v‖ ^ 2 + 15) / 3) := by
  have h := ((((gaussian_const (‖v‖ ^ 4)).add
    (gaussian_energy.scale (2 * ‖v‖ ^ 2))).add gaussian_fourth).sub
      (gaussian_pair v v)).scale (1/3)
  refine h.congr ?_ ?_
  · intro w
    rw [real_inner_comm v w]
    unfold angularValue
    ring
  · rw [real_inner_self_eq_norm_sq]
    ring

/-- The image of half the fourth power of the speed is the required radial polynomial. -/
theorem linear_radial : LinearAction inverseRadial radial := by
  have h := Function.hasTemperateGrowth_norm_sq Vel
  have hr : Function.HasTemperateGrowth inverseRadial := by
    unfold inverseRadial
    simp only [div_eq_mul_inv]
    exact (h.mul h).mul (Function.HasTemperateGrowth.const _)
  have hm : Gaussian inverseRadial (15 / 2) :=
    (gaussian_fourth.scale (1/2)).congr (fun _ => by unfold inverseRadial; ring)
      (by ring)
  refine LinearAction.of_averages hr hm angular_radial partner_radial fun v => ?_
  unfold inverseRadial radial C
  ring

/-- Quartic stress and scalar radial term combined, without requiring a vanishing
trace of the coefficient matrix. -/
theorem linear_matrix (A : Table) :
    LinearAction (fun v => dual₂ inverseQuartic A v + (∑ i, A i i) * inverseRadial v)
      (fun v => (C v - 1) * quad A v - C v * ∑ i, A i i) := by
  have h₁ := LinearAction.sum Finset.univ fun i : Idx =>
    LinearAction.sum Finset.univ fun j : Idx =>
      (linear_inverse_quartic (axis i) (axis j)).scale (A i j)
  have h₂ := linear_radial.scale (∑ i, A i i)
  have he (v) : dual₂ quartic A v = (C v - 1) * dual₂ stress A v := by
    simp only [dual₂,quartic,Finset.mul_sum,mul_left_comm]
  refine (h₁.add h₂).congr (fun _ => rfl) fun v => ?_
  change dual₂ quartic A v + _ = _
  rw [he,stress_contract]
  unfold radial
  ring

end BoltzmannBlowup.Fluid.Thermal.Profile
