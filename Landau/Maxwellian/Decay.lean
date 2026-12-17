module

public import Landau.Maxwellian.Derivatives
public import Landau.Conservation.Localization

/-!
# Absolute convergence for the local Maxwellian

Section 1.1, (1.1) (`eq:Landau`). Quadratic multiples of the Gaussian
are dominated by the exponential envelope of §4.1. This proves all
the hypotheses on decay used in the Coulomb integration by parts.
-/

@[expose] public section
noncomputable section

open Real
open scoped ContDiff

namespace Landau.Maxwellian

open Conservation

private theorem gaussian_envelope (y : Vel) :
    bracket y ^ 2 * exp (-‖y‖ ^ 2) ≤ 2 * exp (1 - bracket y) := by
  have he : bracket y ^ 2 ≤ 2 * exp (‖y‖ ^ 2 / 2) := by
    rw [bracket_sq]
    linarith only [Real.add_one_le_exp (‖y‖ ^ 2 / 2)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith only [sq_nonneg (bracket y - 1), bracket_sq y]

private theorem polynomial_decay {s A : ℝ} {x : Vel} {f : Vel → ℝ}
    (hs : 0 < s) (ha : 0 ≤ A) (hc : Continuous f)
    (hb : ∀ v, |f v| ≤ A * bracket (x + s • v) ^ 2 * slice s x v) :
    WeightedDecay f := by
  refine WeightedDecay.of_exp (x := x) hs (mul_nonneg ha zero_le_two) hc fun v =>
    (hb v).trans ?_
  rw [mul_assoc, mul_assoc A 2]
  exact mul_le_mul_of_nonneg_left (gaussian_envelope _) ha

private theorem norm_slope_le (s : ℝ) (x v : Vel) (i : Fin 3) :
    |slope s x i v| ≤ 2 * |s| * bracket (x + s • v) ^ 2 := by
  let y := x + s • v
  have hi : |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
  rw [slope, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (hi.trans ((norm_le_bracket y).trans
    (le_self_pow₀ (one_le_bracket _) (by decide)))) (by positivity)

private theorem norm_curvature_le (s : ℝ) (x v : Vel) (i j : Fin 3) :
    |curvature s x i j v| ≤ 6 * s ^ 2 * bracket (x + s • v) ^ 2 := by
  let y := x + s • v
  have hi (k : Fin 3) : |y k| ≤ bracket y :=
    (show |y k| ≤ ‖y‖ from PiLp.norm_apply_le y k).trans (norm_le_bracket y)
  have h₁ : |4 * s ^ 2 * (y i * y j)| ≤ 4 * s ^ 2 * bracket y ^ 2 := by
    rw [abs_mul, abs_mul (y i), abs_of_nonneg (by positivity : 0 ≤ 4 * s ^ 2), sq (bracket _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hi i) (hi j) (abs_nonneg _) (bracket_pos y).le) (by positivity)
  have h₂ : |if j = i then 2 * s ^ 2 else 0| ≤ 2 * s ^ 2 * bracket y ^ 2 := by
    split
    · rw [abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_bracket y))
    · rw [abs_zero]
      positivity
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp only [y]; ring))

/-- Before focusing each Maxwellian velocity slice satisfies the decay
conditions on the density and the first two velocity derivatives. -/
theorem decay {s : ℝ} (hs : 0 < s) (x : Vel) : Slice (slice s x) := by
  have hc := smooth_slice s x
  have hd := hc.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  refine ⟨hc, ?_, ?_, ?_⟩
  · refine polynomial_decay (x := x) hs zero_le_one hc.continuous fun v => ?_
    rw [abs_of_pos (show 0 < slice s x v from exp_pos _), one_mul]
    exact le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (one_le_bracket _))
  · intro i
    refine polynomial_decay (x := x) hs (by positivity : 0 ≤ 2 * |s|)
      (hd.continuous.clm_apply continuous_const) fun v => ?_
    rw [first_eq, abs_mul, abs_of_pos (show 0 < slice s x v from exp_pos _)]
    exact mul_le_mul_of_nonneg_right (norm_slope_le _ _ _ _) (exp_pos _).le
  · intro i j
    refine polynomial_decay (x := x) hs (by positivity : 0 ≤ 6 * s ^ 2)
      ((he.continuous.clm_apply continuous_const).clm_apply continuous_const) fun v => ?_
    rw [second_eq, abs_mul, abs_of_pos (show 0 < slice s x v from exp_pos _)]
    exact mul_le_mul_of_nonneg_right (norm_curvature_le _ _ _ _ _) (exp_pos _).le

end Landau.Maxwellian
