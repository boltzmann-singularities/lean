module

public import Landau.Conservation.Decay
public import Landau.Data.Moments

/-!
# Decay of velocity slices before the focus

Section 4.1, using (3.1) (`eq:norm`). At fixed x and positive time
remaining s, the exponential in x + sv absorbs all powers of the
velocity bracket. The factors from up to two scaled derivatives are
absorbed directly by the amplitude B.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Landau.Conservation

/-- Two or fewer derivatives in (3.1) leave the exponential envelope. -/
theorem weight_le_exp {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ 2) (y v : Vel) :
    weight j s y v ≤ 4 * exp (1 - bracket y) := by
  have hd := D_pos (bracket_pos v)
  have hz : s * zeta y v ≤ D (bracket v) :=
    (mul_le_of_le_one_left (show 0 ≤ zeta y v from
      div_nonneg hd.le (bracket_pos _).le) hs.2).trans
      (div_le_self hd.le (one_le_bracket _))
  have hl := one_le_lam hs.1.le y v
  have hl' : lam s y v ≤ 2 * D (bracket v) := by
    rw [lam, two_mul]
    exact add_le_add (one_le_D (one_le_bracket _)) hz
  have hp : P y v ≤ B (bracket v) * exp (1 - bracket y) :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (B_pos (bracket_pos _)).le (Phi_le_one _)) (exp_pos _).le
  calc
    _ ≤ B (bracket v) * exp (1 - bracket y) * (2 * D (bracket v)) ^ 2 :=
      mul_le_mul hp ((pow_le_pow_right₀ hl hj).trans
        (pow_le_pow_left₀ (zero_le_one.trans hl) hl' 2))
        (pow_nonneg (zero_le_one.trans hl) _) ((P_pos _ _).le.trans hp)
    _ = B (bracket v) * D (bracket v) ^ 2 * (4 * exp (1 - bracket y)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (B_mul_D_sq_le_one (bracket_pos v))

/-- At positive remaining time the velocity bracket is controlled by the
bracket of the moving centre, with constants depending on s and x. -/
theorem bracket_le_shear {s : ℝ} (hs : 0 < s) (x v : Vel) :
    bracket v ≤ (1 + (1 + ‖x‖) / s) * bracket (x + s • v) := by
  have h : s * ‖v‖ ≤ ‖x + s • v‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs] using
      norm_sub_le (x + s • v) x
  refine (bracket_le_one_add_norm v).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add (one_le_bracket _) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm ‖v‖, add_mul, one_mul]
  exact h.trans (add_le_add (norm_le_bracket _)
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_bracket _)))

/-- A fixed velocity slice under the exponential envelope decays faster
than the quadratic weight times Φ. -/
theorem WeightedDecay.of_exp {s A : ℝ} {x : Vel} {f : Vel → ℝ} (hs : 0 < s) (ha : 0 ≤ A)
    (hc : Continuous f) (hb : ∀ v, |f v| ≤ A * exp (1 - bracket (x + s • v))) :
    WeightedDecay f := by
  let R := 1 + (1 + ‖x‖) / s
  refine ⟨hc, A * R ^ 12 * (exp 1 * (12 : ℕ).factorial), by positivity, fun v => ?_⟩
  let y := x + s • v
  have hv := bracket_pos v
  have he : Phi v = 1 / bracket v ^ 10 := by
    rw [Phi, ← bracket_sq, ← pow_mul]
  rw [he, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ = bracket v ^ 12 * |f v| := by ring
    _ ≤ (R * bracket y) ^ 12 * (A * exp (1 - bracket y)) :=
      mul_le_mul (pow_le_pow_left₀ hv.le (bracket_le_shear hs x v) 12) (hb v)
        (abs_nonneg _) (by positivity)
    _ = A * R ^ 12 * (bracket y ^ 12 * exp (1 - bracket y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bracket_pow_mul_exp_le 12 y) (by positivity)

/-- A direct conversion of the bounds on derivatives in §3 to weighted
integrability for each physical velocity slice in §4.1. -/
theorem WeightedDecay.of_weight {j : ℕ} {s A : ℝ} {x : Vel} {f : Vel → ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hj : j ≤ 2) (ha : 0 ≤ A)
    (hc : Continuous f) (hb : ∀ v, |f v| ≤ A * weight j s (x + s • v) v) :
    WeightedDecay f := by
  refine WeightedDecay.of_exp (x := x) hs.1 (mul_nonneg ha (by norm_num : (0 : ℝ) ≤ 4))
    hc fun v => (hb v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_le_exp hs hj _ _) ha

end Landau.Conservation
