module

public import Boltzmann.Conventions
public import Mathlib.Tactic.Module

/-!
# Scales and orthogonal jumps

This is the preliminary geometry for Section 3 (Lemma 2 (`lem:geometry`),
`eq:large`). The length `L` controls the change of both weights under a small
jump. The lemma `orthogonal_drop` applies to the velocity and position
brackets alike. It uses the Pythagorean identity on the difference of the
two jumps, giving explicit constants without projections. The resulting
bound `spatial_quotient` is used for integrable angular kernels.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open scoped RealInnerProductSpace

/-- The scale of a small velocity jump at `(x,v)`. -/
def L (x v : Vel) : ℝ := max 1 (bracket v / bracket x)

/-- The bracket is 1-Lipschitz, upper direction. -/
theorem bracket_add (x y : Vel) : bracket (x + y) ≤ bracket x + ‖y‖ := by
  have hx := bracket_pos x
  apply le_of_sq_le_sq _ (by positivity)
  rw [bracket_sq, add_sq, bracket_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
    mul_le_mul_of_nonneg_right (norm_le_bracket x) (norm_nonneg y)]

/-- The bracket is 1-Lipschitz, lower direction. -/
theorem bracket_sub (x y : Vel) : bracket x ≤ bracket (x + y) + ‖y‖ := by
  simpa using bracket_add (x + y) (-y)

/-- Triangle inequality in bracket form. -/
theorem norm_sub_le_brackets (x y : Vel) : ‖x - y‖ ≤ bracket x + bracket y :=
  (norm_sub_le x y).trans (add_le_add (norm_le_bracket x) (norm_le_bracket y))

/-- On the closed time slab the scaled bracket is controlled by the translated bracket. -/
theorem scaled_bracket_le {a : ℝ} (ha : |a| ≤ 1) (v : Vel) :
    |a| * bracket v ≤ bracket (a • v) := by
  apply le_of_sq_le_sq _ (bracket_pos _).le
  rw [mul_pow, bracket_sq, bracket_sq, norm_smul, Real.norm_eq_abs, mul_pow]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) ha 2]

/-- The bound uV ≤ H + X. -/
theorem u_mul_V_le {t : ℝ} (ht : |1 - t| ≤ 1) (x v : Vel) :
    |1 - t| * bracket v ≤ H t x v + bracket x := by
  refine (scaled_bracket_le ht v).trans ?_
  have h := bracket_sub ((1 - t) • v) x
  rw [add_comm ((1 - t) • v) x] at h
  exact h.trans (add_le_add le_rfl (norm_le_bracket x))

/-- X ≤ H + uV. -/
theorem X_le_H_add_uV (t : ℝ) (x v : Vel) :
    bracket x ≤ H t x v + |1 - t| * bracket v := by
  refine (bracket_sub x ((1 - t) • v)).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_bracket v) (abs_nonneg _)

/-- The small jump scale is at least one. -/
theorem one_le_L (x v : Vel) : 1 ≤ L x v := le_max_left _ _

/-- The small jump scale is positive. -/
theorem L_pos (x v : Vel) : 0 < L x v := zero_lt_one.trans_le (one_le_L x v)

/-- The small jump scale is at most V. -/
theorem L_le_V (x v : Vel) : L x v ≤ bracket v :=
  max_le (one_le_bracket _) (div_le_self (bracket_pos _).le (one_le_bracket _))

/-- The reciprocal scale offsets a velocity power in the ordinary estimate. -/
theorem V_div_L_le_X (x v : Vel) : bracket v / L x v ≤ bracket x := by
  rw [div_le_iff₀ (L_pos _ _), mul_comm, ← div_le_iff₀ (bracket_pos x)]
  exact le_max_right _ _

/-- The bound uL ≤ 2H controls displacement in the transported coordinate. -/
theorem u_mul_L_le {t : ℝ} (ht : |1 - t| ≤ 1) (x v : Vel) :
    |1 - t| * L x v ≤ 2 * H t x v := by
  have hH : 1 ≤ H t x v := one_le_bracket _
  have hx := one_le_bracket x
  unfold L
  rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
  refine max_le (by linarith) ?_
  rw [← mul_div_assoc, div_le_iff₀ (bracket_pos _)]
  nlinarith only [u_mul_V_le ht x v, hH, hx, mul_nonneg (sub_nonneg.mpr hH)
    (sub_nonneg.mpr hx)]

/-- Both brackets are comparable on the small jump region of Section 3. -/
theorem small_jump {t : ℝ} (ht : |1 - t| ≤ 1) {x v q : Vel} (hq : ‖q‖ ≤ L x v / 16) :
    15 / 16 * bracket v ≤ bracket (v + q) ∧ bracket (v + q) ≤ 17 / 16 * bracket v ∧
    7 / 8 * H t x v ≤ H t x (v + q) ∧ H t x (v + q) ≤ 9 / 8 * H t x v := by
  have hv := L_le_V x v
  refine ⟨by linarith only [bracket_sub v q, hq, hv],
    by linarith only [bracket_add v q, hq, hv], ?_⟩
  have hu : ‖(1 - t) • q‖ ≤ H t x v / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_left hq (abs_nonneg (1 - t)), u_mul_L_le ht x v]
  rw [show H t x (v + q) = bracket (Y t x v + (1 - t) • q) by
    simp only [H, Y, smul_add, add_assoc]]
  change ‖(1 - t) • q‖ ≤ bracket (Y t x v) / 8 at hu
  unfold H
  constructor <;> linarith only [hu, bracket_sub (Y t x v) ((1 - t) • q),
    bracket_add (Y t x v) ((1 - t) • q)]

/-- If an orthogonal jump more than halves the bracket, its length is
comparable to the initial bracket and the other displaced bracket controls
the length of the other jump. -/
theorem orthogonal_drop {x h q : Vel} (ho : ⟪h, q⟫ = 0)
    (hd : bracket (x + q) < bracket x / 2) :
    bracket x / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * bracket x ∧ ‖h‖ ≤ 3 * bracket (x + h) := by
  have hq : ‖q‖ ≤ bracket (x + q) + bracket x := by
    simpa using norm_sub_le_brackets (x + q) x
  have hh : ‖h‖ ≤ bracket (x + h) + bracket (x + q) := by
    calc
      ‖h‖ ≤ ‖h - q‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [norm_sub_sq_real, ho, mul_zero, sub_zero]
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ _ := by simpa using norm_sub_le_brackets (x + h) (x + q)
  exact ⟨by linarith only [hd, bracket_sub x q], by linarith only [hd, hq, bracket_pos x],
    by linarith only [hd, hh, bracket_sub x h]⟩

/-- Consequence of a large decrease in the velocity bracket. -/
theorem velocity_drop {z v q : Vel} (ho : ⟪z - v, q⟫ = 0)
    (hd : bracket (v + q) < bracket v / 2) :
    bracket v / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2 * bracket v ∧ ‖z - v‖ ≤ 3 * bracket z := by
  simpa using orthogonal_drop ho hd

/-- Consequence of a large decrease in the spatial bracket. -/
theorem spatial_drop {t : ℝ} {x z v q : Vel} (ho : ⟪z - v, q⟫ = 0)
    (hd : H t x (v + q) < H t x v / 2) :
    H t x v / 2 ≤ |1 - t| * ‖q‖ ∧ |1 - t| * ‖q‖ ≤ 2 * H t x v ∧
      |1 - t| * ‖z - v‖ ≤ 3 * H t x z := by
  have ho' : ⟪(1 - t) • (z - v), (1 - t) • q⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero]
  have hd' : bracket (Y t x v + (1 - t) • q) < bracket (Y t x v) / 2 := by
    simpa only [H, Y, smul_add, add_assoc] using hd
  have hz : Y t x v + (1 - t) • (z - v) = Y t x z := by unfold Y; module
  simpa only [hz, H, norm_smul, Real.norm_eq_abs] using orthogonal_drop ho' hd'

/-- The spatial quotient estimate in the cutoff part of `lem:geometry`.
The factor 6 comes from the elementary two-jump bound above. -/
theorem spatial_quotient {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    {z v q : Vel} (ho : ⟪z - v, q⟫ = 0) (hq : ‖q‖ = ρ * ‖z - v‖) (t : ℝ) (x : Vel) :
    H t x z ^ (-b) * (H t x v / H t x (v + q)) ^ b ≤
      (2 : ℝ) ^ b * H t x z ^ (-b) + (6 : ℝ) ^ b * ρ ^ b * H t x (v + q) ^ (-b) := by
  have hK : 0 < H t x z := bracket_pos _
  have hH : 0 < H t x v := bracket_pos _
  have hH' : 0 < H t x (v + q) := bracket_pos _
  rcases lt_or_ge (H t x (v + q)) (H t x v / 2) with hd|hd
  · have ⟨h₁, _, h₃⟩ := spatial_drop ho hd
    rw [hq, mul_left_comm] at h₁
    have h : H t x v ≤ 6 * ρ * H t x z := by
      linarith only [h₁, mul_le_mul_of_nonneg_left h₃ hρ]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [Real.rpow_neg hK.le, Real.rpow_neg hH'.le, Real.div_rpow hH.le hH'.le,
      ← Real.mul_rpow (by norm_num) hρ]
    have h' := Real.rpow_le_rpow hH.le h hb
    rw [Real.mul_rpow (by positivity) hK.le] at h'
    field_simp
    simpa [mul_comm] using h'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ hH').mpr (by linarith)) hb) (by positivity)

end Boltzmann.Geometry
