module

public import BoltzmannBlowup.Regularity.Weights
public import BoltzmannBlowup.Collision.Measure

/-!
# Incoming and outgoing velocity displacements

In §2 (`sec:regular`) we write both terms of the collision operator in
(1.1) (`eq:BE`) using the relative velocity. The arguments of both fields
then differ from the base phase point by translations. The energy identity
in `Split` is valid under a common translation and dilation.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Regular

/-- The displacements of the two inputs relative to the output velocity.
Both the gain and the loss preserve the sum of squared speeds. -/
structure Split where
  /-- Displacement in the first input. -/
  left : CollisionSpace → Vel
  /-- Displacement in the second input. -/
  right : CollisionSpace → Vel
  /-- The first displacement is continuous in the integration variables. -/
  left_cont : Continuous left
  /-- The second displacement is continuous in the integration variables. -/
  right_cont : Continuous right
  /-- The sum of squares is preserved under every common translation and dilation. -/
  energy : ∀ (x : Vel) (c : ℝ) (p : CollisionSpace),
    ‖x + c • left p‖ ^ 2 + ‖x + c • right p‖ ^ 2 = ‖x‖ ^ 2 + ‖x + c • p.1‖ ^ 2

/-- The two inputs of the gain. -/
def outgoing : Split where
  left := fun p => postV 0 p.1 p.2
  right := fun p => postW 0 p.1 p.2
  left_cont := by unfold postV; fun_prop
  right_cont := by unfold postW; fun_prop
  energy := by
    intro x c p
    have hs : ‖p.2.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
    simpa only [smul_zero, add_zero] using shifted_energy x 0 p.1 p.2 c hs

/-- The two inputs of the loss. -/
def incoming : Split where
  left := fun _ => 0
  right := Prod.fst
  left_cont := continuous_const
  right_cont := continuous_fst
  energy := by simp

/-- Initial phase point whose position at time `t` agrees with the output
and whose velocity is displaced by `b`. -/
def shift (t : ℝ) (z : Phase) (b : Vel) : Phase := z + (-t • b, b)

end BoltzmannBlowup.Regular
