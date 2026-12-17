module

public import Landau.Numeric.Integrals

/-!
# Numerical pointwise estimates for absolute entropy and position

Section 4.1 of Theorem 1 (`theo:main`). The logarithmic growth
estimate for the unit profile and a two-sided comparison suffice to
control the absolute entropy. A lower bound for the exponential at
half the spatial bracket gives a direct bound on the physical position
moment in the same moving energy envelope.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Landau.Numeric

variable {ε r s : ℝ} {y x v : Vel}

/-- Logarithmic cost of a two-sided pointwise comparison. -/
theorem abs_log_le (hε : 0 < ε) (hl : ε * P y v / 2 ≤ r)
    (hu : r ≤ 2 * ε * P y v) :
    |log r| ≤ (27 + |log ε|) * (bracket y + bracket v) := by
  have hp := P_pos y v
  have hr : 0 < r := (half_pos (mul_pos hε hp)).trans_le hl
  have h₀ := log_le_log (half_pos (mul_pos hε hp)) hl
  rw [log_div (mul_pos hε hp).ne' (by norm_num), log_mul hε.ne' hp.ne'] at h₀
  have h₁ := log_le_log hr
    (hu.trans (mul_le_of_le_one_right (by positivity)
      ((P_le_B _ _).trans (B_le_one (one_le_bracket _)))))
  rw [log_mul (by norm_num) hε.ne'] at h₁
  have h₂ := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h₃ : 1 ≤ bracket y + bracket v :=
    (one_le_bracket y).trans (le_add_of_nonneg_right (bracket_pos v).le)
  have h₄ := le_mul_of_one_le_right (abs_nonneg (log ε)) h₃
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [h₀, h₂, h₃, h₄, log_P_lower y v, neg_le_abs (log ε)]
  · linarith only [h₁, h₂, h₃, h₄, le_abs_self (log ε)]

/-- The velocity-weighted absolute entropy density has the same
integrable envelope as the second moments. -/
theorem entropy_flux_le (hε : 0 < ε) (hl : ε * P y v / 2 ≤ r)
    (hu : r ≤ 2 * ε * P y v) :
    bracket v * (r * |log r|) ≤ 4 * ε * (27 + |log ε|) * energyEnvelope (y,v) := by
  have hp := P_pos y v
  have hv := bracket_pos v
  calc
    _ ≤ bracket v * (2 * ε * P y v * ((27 + |log ε|) * (bracket y + bracket v))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hu (abs_log_le hε hl hu) (abs_nonneg _) (by positivity)) hv.le
    _ = 2 * ε * (27 + |log ε|) * (bracket v * entropyWeight (y,v)) := by
      unfold entropyWeight
      dsimp only
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (entropyFluxWeight_le (y,v))
      (by positivity : 0 ≤ 2 * ε * (27 + |log ε|))).trans_eq (by ring)

/-- Removal of two moving spatial brackets against the exponential. -/
theorem bracket_sq_exp_le (y : Vel) : bracket y ^ 2 * exp (1 - bracket y) ≤ 2 := by
  have hy := bracket_pos y
  have h₀ : bracket y / 2 ≤ exp (bracket y / 2 - 1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (bracket y / 2 - 1)
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [sq (exp _), ← exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (1 - bracket y)).le
  rw [← exp_add, show bracket y / 2 - 1 + (bracket y / 2 - 1) + (1 - bracket y) = -1 by ring,
    exp_neg] at h₂
  have h₃ : (exp 1)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  linarith only [h₂, h₃]

private theorem position_exp_le (hs : s ∈ Icc (0 : ℝ) 1) (x v : Vel) :
    ‖x‖ ^ 2 * exp (1 - bracket (x + s • v)) ≤ 6 * bracket v ^ 2 := by
  let y := x + s • v
  have hx : ‖x‖ ≤ bracket y + bracket v := by
    have h := norm_sub_le (x + s • v) (s • v)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h
    exact h.trans (add_le_add (norm_le_bracket _)
      ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_le_bracket _)))
  have h₀ : ‖x‖ ^ 2 ≤ 2 * bracket y ^ 2 + 2 * bracket v ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg x) hx 2, sq_nonneg (bracket y - bracket v)]
  have h₁ := mul_le_of_le_one_right (sq_nonneg (bracket v))
    (exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket y)))
  change ‖x‖ ^ 2 * exp (1 - bracket y) ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₀ (exp_pos (1 - bracket y)).le,
    bracket_sq_exp_le y, h₁, one_le_pow₀ (n := 2) (one_le_bracket v)]

/-- Direct estimate for the spatial moment, uniform in the shear time. -/
theorem position_le (hε : 0 < ε) (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : r ≤ 2 * ε * P (x + s • v) v) :
    ‖x‖ ^ 2 * r ≤ 12 * ε * energyEnvelope (x + s • v,v) := by
  let y := x + s • v
  have hp := mul_nonneg (B_pos (bracket_pos v)).le (Phi_pos (D (bracket v) • y)).le
  calc
    _ ≤ ‖x‖ ^ 2 * (2 * ε * P y v) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = 2 * ε * ((B (bracket v) * Phi (D (bracket v) • y)) *
        (‖x‖ ^ 2 * exp (1 - bracket y))) := by unfold P; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (position_exp_le hs x v) hp)
      (by positivity : 0 ≤ 2 * ε)).trans_eq (by simp only [energyEnvelope, y]; ring)

end Landau.Numeric
