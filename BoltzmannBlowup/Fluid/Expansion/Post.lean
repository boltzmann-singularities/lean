module

public import BoltzmannBlowup.Fluid.Expansion.Modes

/-!
# Post-collisional averages on the unit sphere

These are the angular integrations in the polynomial calculation for §2
(`sec:regular`). Even the quartic mode requires only the covariance since
the outgoing squared speeds are affine in the angular variable.
Main results `angular_stress`, `angular_heat`, `angular_cubic` and
`angular_quartic`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- Sum of the values of a polynomial at the two outgoing velocities. -/
def postPair (P : Vel → ℝ) (v w : Vel) (σ : Direction) : ℝ :=
  P (postV v w σ.val) + P (postW v w σ.val)

private theorem postV_projection (v w a : Vel) (σ : Direction) :
    ⟪postV v w σ.val, a⟫ = (⟪v + w, a⟫ + ‖v - w‖ * ⟪σ.val, a⟫) / 2 := by
  rw [postV, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  ring

private theorem postW_projection (v w a : Vel) (σ : Direction) :
    ⟪postW v w σ.val, a⟫ = (⟪v + w, a⟫ - ‖v - w‖ * ⟪σ.val, a⟫) / 2 := by
  rw [postW, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  ring

private theorem post_speed (v w : Vel) (σ : Direction) :
    ‖postV v w σ.val‖ ^ 2 =
      (‖v‖ ^ 2 + ‖w‖ ^ 2 + ‖v - w‖ * ⟪σ.val, v + w⟫) / 2 ∧
    ‖postW v w σ.val‖ ^ 2 =
      (‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ * ⟪σ.val, v + w⟫) / 2 := by
  obtain ⟨hv, hw⟩ := outgoing_brackets v w σ.val (norm_direction σ)
  simp only [bracket_sq, real_inner_comm σ.val (v + w)] at hv hw
  constructor <;> linarith only [hv, hw]

/-- Average of the outgoing traceless stress. -/
theorem angular_stress (a b v w : Vel) :
    Angular (postPair (stress a b) v w) (stress a b (v + w) / 2) := by
  have h := (angular_const (⟪v + w, a⟫ * ⟪v + w, b⟫ / 2 -
    ⟪a, b⟫ * (‖v‖ ^ 2 + ‖w‖ ^ 2) / 3)).add ((angular_pair a b).scale (‖v - w‖ ^ 2 / 2))
  refine h.congr ?_ ?_
  · intro σ
    simp only [postPair, stress, postV_projection, postW_projection,
      (post_speed v w σ).1, (post_speed v w σ).2]
    ring
  · rw [stress, norm_add_sq_real, norm_sub_sq_real]
    ring

/-- Average of the outgoing thermal flux. -/
theorem angular_heat (a v w : Vel) :
    Angular (postPair (heat a) v w)
      (((‖v‖ ^ 2 + ‖w‖ ^ 2) / 3 - ⟪v, w⟫ / 6 - 5 / 2) * ⟪v + w, a⟫) := by
  have h := (angular_const (((‖v‖ ^ 2 + ‖w‖ ^ 2) / 4 - 5 / 2) * ⟪v + w, a⟫)).add
    ((angular_pair (v + w) a).scale (‖v - w‖ ^ 2 / 4))
  refine h.congr ?_ ?_
  · intro σ
    simp only [postPair, heat, C, postV_projection, postW_projection,
      (post_speed v w σ).1, (post_speed v w σ).2]
    ring
  · rw [norm_sub_sq_real]
    ring

/-- Average of the outgoing cubic tensor. -/
theorem angular_cubic (a b c v w : Vel) :
    Angular (postPair (cubic a b c) v w)
      (cubic a b c (v + w) / 4 + ‖v - w‖ ^ 2 * cubicTrace a b c (v + w) / 12) := by
  have h := (angular_const (cubic a b c (v + w) / 4)).add
    (((((angular_pair a b).scale ⟪v + w, c⟫).add
      ((angular_pair b c).scale ⟪v + w, a⟫)).add
      ((angular_pair a c).scale ⟪v + w, b⟫)).scale (‖v - w‖ ^ 2 / 4))
  refine h.congr ?_ ?_
  · intro σ
    simp only [postPair, cubic, postV_projection, postW_projection]
    ring
  · unfold cubicTrace
    ring

/-- Average of the outgoing fourth-order mode. -/
theorem angular_quartic (a b v w : Vel) :
    Angular (postPair (quartic a b) v w)
      ((5 * (‖v‖ ^ 2 + ‖w‖ ^ 2) / 24 - ⟪v, w⟫ / 6 - 7 / 4) *
        stress a b (v + w)) := by
  have h := (((angular_stress a b v w).scale
    ((‖v‖ ^ 2 + ‖w‖ ^ 2) / 4 - 7 / 2)).add
    ((((angular_pair (v + w) b).scale ⟪v + w, a⟫).add
      ((angular_pair (v + w) a).scale ⟪v + w, b⟫)).scale (‖v - w‖ ^ 2 / 8))).sub
      ((angular_pair (v + w) (v + w)).scale (‖v - w‖ ^ 2 * ⟪a, b⟫ / 12))
  refine h.congr ?_ ?_
  · intro σ
    simp only [postPair, quartic, C, stress, postV_projection, postW_projection,
      (post_speed v w σ).1, (post_speed v w σ).2]
    ring
  · rw [real_inner_self_eq_norm_sq, stress, norm_add_sq_real, norm_sub_sq_real]
    ring

end BoltzmannBlowup.Fluid.Expansion
