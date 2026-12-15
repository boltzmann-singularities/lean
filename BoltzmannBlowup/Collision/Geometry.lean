module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Elastic collisions for Maxwell molecules

The two outgoing velocities in (1.1), `eq:BE`, conserve momentum
and kinetic energy. The squared velocity weights have opposite
angular terms. This identity is used in estimates on the gain.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowup

/-- First outgoing velocity in `eq:BE`. -/
def postV (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w + ‖v - w‖ • σ)

/-- Second outgoing velocity in `eq:BE`. -/
def postW (v w σ : Vel) : Vel := (1 / 2 : ℝ) • (v + w - ‖v - w‖ • σ)

/-- Momentum is conserved, including when the relative velocity vanishes. -/
theorem collision_momentum (v w σ : Vel) : postV v w σ + postW v w σ = v + w := by
  unfold postV postW
  module

/-- The outgoing relative velocity has the prescribed direction and speed. -/
theorem collision_relative (v w σ : Vel) :
    postV v w σ - postW v w σ = ‖v - w‖ • σ := by
  unfold postV postW
  module

/-- The sum of squared norms is invariant after a common translation
and scalar multiplication of both velocities. -/
theorem shifted_energy (x v w σ : Vel) (c : ℝ) (hσ : ‖σ‖ = 1) :
    ‖x + c • postV v w σ‖ ^ 2 + ‖x + c • postW v w σ‖ ^ 2 =
      ‖x + c • v‖ ^ 2 + ‖x + c • w‖ ^ 2 := by
  have hs : x + c • postV v w σ + (x + c • postW v w σ) =
      x + c • v + (x + c • w) := by
    unfold postV postW
    module
  have hd : ‖x + c • postV v w σ - (x + c • postW v w σ)‖ =
      ‖x + c • v - (x + c • w)‖ := by
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, ← smul_sub,
      collision_relative]
    simp only [norm_smul, hσ, mul_one, Real.norm_of_nonneg (norm_nonneg (v - w))]
  have h := parallelogram_law_with_norm ℝ (x + c • postV v w σ) (x + c • postW v w σ)
  rw [hs, hd] at h
  linarith only [h, parallelogram_law_with_norm ℝ (x + c • v) (x + c • w)]

/-- Kinetic energy is conserved in `eq:BE`. -/
theorem collision_energy (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖postV v w σ‖ ^ 2 + ‖postW v w σ‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simpa only [one_smul, zero_add] using shifted_energy 0 v w σ 1 hσ

/-- Squaring removes the square root in the Japanese bracket. -/
theorem bracket_sq (v : Vel) : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
  unfold bracket
  exact Real.sq_sqrt (by positivity)

/-- The two squared brackets expressed through the scattering direction.
The formula also applies when the angular axis is zero. -/
theorem outgoing_brackets (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    bracket (postV v w σ) ^ 2 = (bracket v ^ 2 + bracket w ^ 2) / 2 +
      ‖v - w‖ * inner ℝ (v + w) σ / 2 ∧
    bracket (postW v w σ) ^ 2 = (bracket v ^ 2 + bracket w ^ 2) / 2 -
      ‖v - w‖ * inner ℝ (v + w) σ / 2 := by
  simp only [bracket_sq]
  have h : ‖postV v w σ‖ ^ 2 = (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 +
      ‖v - w‖ * inner ℝ (v + w) σ / 2 := by
    unfold postV
    rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      mul_pow, norm_add_sq_real (v + w), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (norm_nonneg (v - w)), hσ, mul_one]
    linarith only [parallelogram_law_with_norm ℝ v w]
  constructor <;> linarith only [h, collision_energy v w σ hσ]

end BoltzmannBlowup
