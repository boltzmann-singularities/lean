module

public import BoltzmannBlowup.Schwartz.Weight

/-!
# Translating the Gaussian weight in phase space

In the proof of Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`),
differences translate the factors in the collision integrand. An
arbitrarily small loss of Gaussian rate suffices for bounded shifts.
For the extreme terms of the product rule `weight_short` gives a
numerical bound independent of the order of differentiation.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Schwartz

open Regular

private theorem bracket_translate {D : ℝ} {s : Phase} (hs : ‖s‖ ≤ D) (z : Phase) :
    bracket z.2 ≤ (1 + D) * bracket (z+s).2 := by
  have hD := (norm_nonneg _).trans hs
  have h : ‖z.2‖ ≤ ‖(z+s).2‖ + D := by
    have h₁ := norm_sub_le (z.2+s.2) s.2
    rw [add_sub_cancel_right] at h₁
    exact h₁.trans (add_le_add le_rfl ((norm_snd_le s).trans hs))
  have h₁ : bracket z.2 ≤ bracket (z+s).2 + D := by
    have hp := bracket_pos (z+s).2
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,bracket_sq z.2,bracket_sq (z+s).2,
      mul_le_mul_of_nonneg_right (norm_le_bracket (z+s).2) hD]
  linarith only [h₁, mul_le_mul_of_nonneg_left (bracket_one (z+s).2) hD]

private theorem gaussian_translate {x y D c b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : x ≤ y + D) (hd : 0 ≤ D) (hc : 0 ≤ c) (hc' : c ≤ 1) (hcb : c < b) :
    -b * y ^ 2 ≤ D ^ 2 + D ^ 2 / (b-c) + -c * x ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hh 2) hc
  have h₂ := mul_le_mul_of_nonneg_right hc' (show 0 ≤ 2 * y * D + D ^ 2 by positivity)
  have h₃ : 2 * y * D - (b-c) * y ^ 2 ≤ D ^ 2 / (b-c) := by
    rw [le_div_iff₀ (sub_pos.mpr hcb)]
    nlinarith only [sq_nonneg ((b-c) * y - D)]
  linarith only [h₁,h₂,h₃]

/-- Arbitrary bounded translations cost a small loss of Gaussian rate. -/
theorem weight_shift (k : Kernel) {D c b : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hcb : c < b)
    (z s : Phase) (hs : ‖s‖ ≤ D) :
    weight k b (z+s) ≤
      ((1+D)^5 * Real.exp ((2*D)^2 + (2*D)^2 / (b-c))) * weight k c z := by
  have hD := (norm_nonneg _).trans hs
  have hy : ‖Y z‖ ≤ ‖Y (z+s)‖ + 2 * D := by
    rw [Y_add]
    have h := norm_sub_le (Y z + Y s) (Y s)
    rw [add_sub_cancel_right] at h
    linarith only [h, Y_norm s, hs]
  have hg : Real.exp (-b * ‖Y (z+s)‖ ^ 2) ≤
      Real.exp ((2*D)^2 + (2*D)^2 / (b-c)) * Real.exp (-c * ‖Y z‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    exact gaussian_translate (norm_nonneg _) (norm_nonneg _) hy (by positivity) hc hc' hcb
  have hp := profile_scale k (le_add_of_nonneg_right hD) (bracket_translate hs z)
  exact (mul_le_mul hp hg (Real.exp_pos _).le
    ((profile_pos ..).le.trans hp)).trans_eq (mul_mul_mul_comm _ _ _ _)

/-- Uniform control of the undistributed factor in each extreme term
of the finite-difference expansion. -/
theorem weight_short (k : Kernel) {c : ℝ} (hc : c ≤ 1/2) (z s : Phase) (hs : ‖s‖ ≤ 1/100) :
    weight k 1 (z+s) ≤ 2 * weight k c z := by
  refine (weight_shift k (b := 1) (c := 1/2) (by norm_num) (by norm_num)
    (by norm_num) z s hs).trans ?_
  apply mul_le_mul _ (weight_mono k hc z) (weight_pos ..).le (by norm_num)
  refine (mul_le_mul_of_nonneg_left
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ (1+1/100)^5)).trans ?_
  norm_num

/-- For the solution this makes the coefficient at most four times
the amplitude, even in the term with a shifted low-order factor. -/
theorem Solution.translated {k : Kernel} {d c : ℝ} {g : Phase → ℝ} {F : Field}
    (h : Solution k d g F) (hc : c ≤ 1/2) (t : ℝ) (ht : 0 ≤ t)
    (z s : Phase) (hs : ‖s‖ ≤ 1/100) :
    |F t (z+s)| ≤ 4*d * weight k c z := by
  refine (h.bound t ht _).trans ?_
  exact (mul_le_mul_of_nonneg_left (weight_short k hc z s hs)
    (mul_nonneg (by norm_num) h.positive.le)).trans_eq (by ring)

end BoltzmannBlowup.Schwartz
