module

public import BoltzmannBlowup.Mild.Estimates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

/-!
# A numerical smallness condition

For `theo:main` (Theorem 1) use the same `threshold` at every γ.
The bounds in `eq:tail` (2.3) and `eq:angular` (2.4) make it possible
to use `lineConstant` for each term in `eq:line` (2.2). The arithmetic
here separates the scalar factors from the integrals and provides
explicit margins for `eq:map` (2.5) and `eq:remainder` (2.8).
-/

@[expose] public section
noncomputable section

open Real

namespace BoltzmannBlowup.SmallData

/-- Uniform bound on each of the two time-integrated terms, separately. -/
def lineConstant : ℝ := 4096

/-- Amplitude threshold, independent of the potential. -/
def threshold : ℝ := 1 / 2 ^ 16

/-- The Gaussian line factor costs at most two. -/
theorem gaussian_factor : π ≤ 4 ∧ √π ≤ 2 := by
  refine ⟨Real.pi_le_four, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
  linarith only [Real.pi_le_four]

/-- Unscaled scalar bounds for the split integral at γ = 0, the two
velocity ranges at γ = 1, and the summed loss tail at M = 1. -/
theorem endpoint_arithmetic :
    256 * π + 128 * π / 3 ≤ 2048 ∧
    8 * π ^ 2 ≤ 2048 ∧ 32 * π ^ 2 / 3 ≤ 2048 ∧
    2 * (2 * π + 32 * π / 3) = 76 * π / 3 ∧ 76 * π / 3 ≤ 2048 := by
  have hp := gaussian_factor.1
  have hp₂ := pow_le_pow_left₀ Real.pi_pos.le hp 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hp]
  · linarith only [hp₂]
  · linarith only [hp₂]
  · ring
  · linarith only [hp]

/-- Uniform arithmetic after the Hölder step for the gain. Here A and B
are nonnegative upper bounds for the endpoint integrals. -/
theorem interpolated_gain {A B γ : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 2048)
    (hb : 0 ≤ B) (hb' : B ≤ 2048) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    √π * (A ^ (1 - γ) * B ^ γ) ≤ lineConstant := by
  have h : A ^ (1 - γ) * B ^ γ ≤ (2048 : ℝ) ^ (1 - γ) * (2048 : ℝ) ^ γ :=
    mul_le_mul (Real.rpow_le_rpow ha ha' (sub_nonneg.mpr hγ'))
      (Real.rpow_le_rpow hb hb' hγ) (Real.rpow_nonneg hb _) (by positivity)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2048), sub_add_cancel, Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans (by
    unfold lineConstant
    linarith only [gaussian_factor.2])

/-- The scalar loss bound including the Gaussian line factor. -/
theorem scaled_loss : √π * (76 * π / 3) ≤ lineConstant := by
  refine (mul_le_mul_of_nonneg_left endpoint_arithmetic.2.2.2.2 (Real.sqrt_nonneg _)).trans ?_
  unfold lineConstant
  linarith only [gaussian_factor.2]

/-- For the chosen threshold, the common dimensionless factor is at
most one sixteenth. -/
theorem threshold_smallness {ε : ℝ} (hε : ε ≤ threshold) :
    lineConstant * ε ≤ 1/16 := by
  unfold threshold at hε
  unfold lineConstant
  norm_num at hε
  linarith only [hε]

/-- Both image bounds put the iterates back in the ball of radius 2ε.
The positive and signed maps have Lipschitz bounds at most 21/64 and
1/2 respectively. The last estimate controls the moment and gain
remainder recurrences alike. -/
theorem iteration_bounds {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ threshold) :
    ε + 4 * lineConstant * ε ^ 2 ≤ 2 * ε ∧
    ε + 8 * lineConstant * ε ^ 2 ≤ 2 * ε ∧
    5 * lineConstant * ε + 4 * lineConstant ^ 2 * ε ^ 2 ≤ 21/64 ∧
    8 * lineConstant * ε ≤ 1/2 ∧ 2 * lineConstant * ε ≤ 1/8 := by
  have h := threshold_smallness hε
  have hm := mul_le_mul_of_nonneg_right h h₀.le
  have hs := pow_le_pow_left₀ (show 0 ≤ lineConstant * ε by unfold lineConstant; positivity) h 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hm, h₀]
  · nlinarith only [hm, h₀]
  · rw [mul_pow] at hs
    nlinarith only [h, hs]
  · linarith only [h]
  · linarith only [h]

/-- A finite moment recurrence with the chosen coefficient stays
uniformly bounded at every iteration. -/
theorem uniform_moments {ε M : ℝ} (h₀ : 0 < ε) (hε : ε ≤ threshold)
    (hM : 0 ≤ M) (A : ℕ → ℝ) (hA : A 0 = 0)
    (hs : ∀ n, A (n + 1) ≤ M + 2 * lineConstant * ε * A n) (n : ℕ) :
    A n ≤ 2 * M := by
  refine Estimates.moment_iteration A (k := 2 * lineConstant * ε) hM ?_ ?_ hA hs n
  · unfold lineConstant
    positivity
  · exact (iteration_bounds h₀ hε).2.2.2.2.trans (by norm_num)

/-- The limiting gain remainder vanishes once its finite nonnegative limit
satisfies the scalar inequality obtained by sending the two errors to zero. -/
theorem zero_remainder {ε H : ℝ} (h₀ : 0 < ε) (hε : ε ≤ threshold)
    (hH : 0 ≤ H) (h : H ≤ 2 * lineConstant * ε * H) : H = 0 := by
  have hmul := mul_le_mul_of_nonneg_right (iteration_bounds h₀ hε).2.2.2.2 hH
  nlinarith only [hmul, h, hH]

end BoltzmannBlowup.SmallData
