module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lower bound on a dyadic velocity shell

In §2 the proof of `eq:sing` uses a radial logarithmic
integral. For the divergence alone a smaller harmonic lower bound suffices.
`shell_lower` applies to the actual velocity profile in `eq:datum`, with the
speed at zero velocity from `eq:boltzmann`, for all `γ ∈ [0,1]`. It is independent of the
solution and involves no assumption on the nonlinear evolution.

§2.6, `eq:sing` (1.3).
-/

@[expose] public section

namespace BoltzmannBlowup

/-- The Japanese bracket on the ball of radius `2^(n+1)`. -/
theorem shell_bracket {n : ℕ} {w : Vel} (hu : ‖w‖ < (2 : ℝ) ^ (n + 1)) :
    0 < bracket w ∧ bracket w ≤ 4 * (2 : ℝ) ^ n := by
  have hR : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hu
  unfold bracket
  refine ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have h₁ := pow_le_pow_left₀ (norm_nonneg w) hu.le 2
  have h₂ := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR 2
  nlinarith only [h₁, h₂]

/-- A uniform linear majorant in `n` for the logarithmic part of the
denominator on each shell. The exponent `9/10` can be decreased to any
smaller exponent in this estimate. -/
theorem shell_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), 0 < x → x ≤ 4 * (2 : ℝ) ^ n →
      0 < Real.log (Real.exp 1 + x) ^ (9 / 10 : ℝ) ∧
        Real.log (Real.exp 1 + x) ^ (9 / 10 : ℝ) ≤ C * ((n : ℝ) + 1) := by
  have he := Real.exp_pos 1
  have h₀ : 1 ≤ Real.log (Real.exp 1 + 4) := by
    simpa only [Real.log_exp] using
      Real.log_le_log he (show Real.exp 1 ≤ Real.exp 1 + 4 by linarith)
  have h₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨Real.log (Real.exp 1 + 4) + Real.log 2, by linarith, ?_⟩
  intro n x hx hxR
  have hR : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hl : 1 ≤ Real.log (Real.exp 1 + x) := by
    simpa only [Real.log_exp] using
      Real.log_le_log he (show Real.exp 1 ≤ Real.exp 1 + x by linarith)
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  calc
    _ ≤ Real.log (Real.exp 1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ Real.log ((Real.exp 1 + 4) * (2 : ℝ) ^ n) := by
      rw [Real.rpow_one]
      apply Real.log_le_log (by positivity)
      linarith only [hxR, mul_le_mul_of_nonneg_left hR he.le]
    _ ≤ _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      linarith only [h₂, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        (show 0 ≤ Real.log (Real.exp 1 + 4) by linarith)]

/-- The cubic decay exactly cancels the scaling of three-dimensional
shell volume. The remaining factor dominates the harmonic sequence. -/
theorem shell_lower (k : Kernel) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (w : Vel),
      (2 : ℝ) ^ n ≤ ‖w‖ → ‖w‖ < (2 : ℝ) ^ (n + 1) →
        c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 ≤ speed k w * profile k w := by
  obtain ⟨C, hC, hlog⟩ := shell_log_bound
  refine ⟨(256 * C)⁻¹, by positivity, ?_⟩
  intro n w hl hu
  obtain ⟨hb, hbR⟩ := shell_bracket hu
  obtain ⟨hL, hLC⟩ := hlog n (bracket w) hb hbR
  have hd := mul_pos (Real.rpow_pos_of_pos hb (degree k)) hL
  have hγ : bracket w ^ k.γ ≤ 4 * ‖w‖ ^ k.γ := by
    calc
      _ ≤ (4 * ‖w‖) ^ k.γ := Real.rpow_le_rpow hb.le (by linarith only [hbR, hl]) k.nonneg
      _ = (4 : ℝ) ^ k.γ * ‖w‖ ^ k.γ := Real.mul_rpow (by norm_num) (norm_nonneg w)
      _ ≤ (4 : ℝ) ^ (1 : ℝ) * ‖w‖ ^ k.γ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) k.le_one)
          (Real.rpow_nonneg (norm_nonneg w) _)
      _ = _ := by rw [Real.rpow_one]
  have hp : bracket w ^ degree k ≤ (4 * (2 : ℝ) ^ n) ^ 3 * (4 * ‖w‖ ^ k.γ) := by
    rw [degree, Real.rpow_add hb, Real.rpow_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ hb.le hbR 3) hγ (Real.rpow_nonneg hb.le _) (by positivity)
  unfold profile
  rw [← mul_inv, div_eq_mul_inv, ← mul_inv, ← one_div, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) hd, one_mul]
  refine (mul_le_mul hp hLC hL.le (by positivity)).trans ?_
  unfold speed
  exact le_of_eq (by ring)

end BoltzmannBlowup
