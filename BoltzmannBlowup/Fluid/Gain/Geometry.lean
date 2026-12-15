module

public import BoltzmannBlowup.Fluid.Gain.Bounds
public import BoltzmannBlowup.Regularity.SharpWeights
public import Mathlib.Tactic.GCongr

/-!
# Geometry of the ordered gain

Section 4, `eq:plane`. The faster velocity controls the outgoing
brackets and the relative speed. The lemmas `ordered_geometry` and
`decay_compare` pass this comparison to polynomial weights.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)

namespace BoltzmannBlowup.Fluid.Gain

/-- Lipschitz estimate for the velocity bracket. -/
theorem bracket_triangle (v z : Vel) : bracket v ≤ ‖z - v‖ + bracket z := by
  have ht : ‖v‖ ≤ ‖z - v‖ + ‖z‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add v z
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (bracket_pos _).le)
  nlinarith only [bracket_sq v, bracket_sq z,
    pow_le_pow_left₀ (norm_nonneg _) ht 2,
    mul_le_mul_of_nonneg_left (norm_le_bracket z) (norm_nonneg (z - v))]

/-- A comparison of scales gives a comparison of inverse powers. -/
theorem decay_compare {X Y c j : ℝ} (hx : 0 < X) (hy : 0 < Y) (hc : 0 < c)
    (hj : 0 ≤ j) (h : X ≤ c * Y) : Y ^ (-j) ≤ c ^ j * X ^ (-j) := by
  calc
    _ = c ^ j * (c * Y) ^ (-j) := by
      rw [Real.mul_rpow hc.le hy.le, ← mul_assoc, ← Real.rpow_add hc,
        add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.mpr hj)) (by positivity)

/-- Polynomial decay drops when the exponent increases. -/
theorem decay_mono {i j : ℝ} (h : i ≤ j) (v : Vel) :
    bracket v ^ (-j) ≤ bracket v ^ (-i) :=
  Real.rpow_le_rpow_of_exponent_le (bracket_one v) (neg_le_neg h)

/-- The bracket raised to a nonpositive power is bounded by one. -/
theorem decay_le_one {j : ℝ} (hj : 0 ≤ j) (v : Vel) : bracket v ^ (-j) ≤ 1 := by
  simpa only [neg_zero, Real.rpow_zero] using decay_mono hj v

/-- Energy conservation controls the incident velocity and the incoming
relative speed by a fixed multiple of the faster outgoing bracket. -/
theorem ordered_geometry (v : Vel) (p : CollisionSpace)
    (ho : ‖postW v p.1 p.2.val‖ ≤ ‖postV v p.1 p.2.val‖) :
    bracket v ≤ 2 * bracket (postV v p.1 p.2.val) ∧
    bracket (postW v p.1 p.2.val) ≤ bracket (postV v p.1 p.2.val) ∧
    bracket v + ‖v - p.1‖ ≤ 4 * bracket (postV v p.1 p.2.val) := by
  let u := postV v p.1 p.2.val
  let z := postW v p.1 p.2.val
  have hσ : ‖p.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
  have he : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖p.1‖ ^ 2 :=
    collision_energy v p.1 p.2.val hσ
  have hz := pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ ‖u‖ from ho) 2
  have hv : bracket v ≤ 2 * bracket u := by
    apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (bracket_pos _).le)
    nlinarith only [he, hz, bracket_sq v, bracket_sq u, sq_nonneg ‖p.1‖, sq_nonneg ‖u‖]
  have hr : ‖v - p.1‖ = ‖u - z‖ := by
    unfold u z
    rw [collision_relative, norm_smul, hσ, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨hv, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (bracket_pos u).le
    rw [bracket_sq, bracket_sq]
    exact add_le_add_right hz _
  · rw [hr]
    change bracket v + ‖u - z‖ ≤ 4 * bracket u
    linarith only [hv, norm_sub_le u z, show ‖z‖ ≤ ‖u‖ from ho, norm_le_bracket u]

end BoltzmannBlowup.Fluid.Gain
