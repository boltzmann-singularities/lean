module

public import Landau.Singularity.FineRates

/-!
# The integrable loss for one unscaled spatial derivative

Section 4.4 following (4.3) (`eq:Hj`). The two contributions are
Λ(D + Λ²) and s⁻¹ᐟ² + Λ³. The elementary logarithmic inequality
`Lambda_cube_le_half` makes their common bound explicit.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Landau
open Singularity

/-- The cube of the time logarithm is controlled by the half-power loss. -/
theorem Lambda_cube_le_half {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Lambda s ^ 3 ≤ 216 * s ^ (-(1 / 2 : ℝ)) := by
  have hl : Lambda s ≤ 6 * s ^ (-(1 / 6 : ℝ)) := by
    have h := log_le_sub_one_of_pos (rpow_pos_of_pos hs.1 (-(1 / 6 : ℝ)))
    rw [log_rpow hs.1] at h
    rw [Lambda, log_div (exp_pos 1).ne' hs.1.ne', log_exp]
    linarith only [h]
  refine (pow_le_pow_left₀ (zero_le_one.trans (Kernel.one_le_Lambda hs)) hl 3).trans_eq ?_
  rw [mul_pow, ← rpow_mul_natCast hs.1.le]
  norm_num

/-- The growth from differentiating the velocity Hessian once in space. -/
theorem Lambda_mul_first_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel) :
    Lambda s * (D (bracket v) + Lambda s ^ 2) ≤
      218 * (D (bracket v) * s ^ (-(1 / 2 : ℝ))) := by
  have h₁ := mul_le_mul_of_nonneg_right (Lambda_le_half hs.1) (D_pos (bracket_pos v)).le
  have h₂ := le_mul_of_one_le_left (rpow_pos_of_pos hs.1 (-(1 / 2 : ℝ))).le
    (one_le_D (one_le_bracket v))
  linarith only [h₁, h₂, Lambda_cube_le_half hs]

/-- When one derivative lands on a matrix entry the same majorant suffices. -/
theorem spatial_coeff_product {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel)
    {j k : ℕ} (hjk : j + k = 1) :
    coeffRate j s * localGrowth k s v ≤
      218 * (D (bracket v) * s ^ (-(1 / 2 : ℝ))) := by
  rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [coeffRate, localGrowth, ite_true, one_ne_zero, ite_false, pow_one,
      Nat.sub_self, pow_zero, inv_one, one_mul] using Lambda_mul_first_le hs v
  · norm_num [coeffRate, localGrowth]
    have hh := rpow_pos_of_pos hs.1 (-(1 / 2 : ℝ))
    have hD := le_mul_of_one_le_left hh.le (one_le_D (one_le_bracket v))
    linarith only [hh, Lambda_cube_le_half hs, hD]

/-- The differentiated reaction product is of lower or equal order. -/
theorem spatial_reaction_product {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel)
    {j k : ℕ} (hjk : j + k = 1) :
    localGrowth j s v * localGrowth k s v ≤
      218 * (D (bracket v) * s ^ (-(1 / 2 : ℝ))) := by
  have h := (le_mul_of_one_le_left
    (add_nonneg (D_pos (bracket_pos v)).le (sq_nonneg (Lambda s)))
    (Kernel.one_le_Lambda hs)).trans (Lambda_mul_first_le hs v)
  rcases (show j = 0 ∧ k = 1 ∨ j = 1 ∧ k = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simpa [localGrowth] using h

/-- Uniform estimate for the rate outside the region sD ≤ 1. -/
theorem rate_le_half {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel) :
    Rate s v ≤ 2 * s ^ (-(1 / 2 : ℝ)) := by
  have hh := one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hb := rpow_le_one_of_one_le_of_nonpos (one_le_bracket v)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  refine (min_le_right _ _).trans ?_
  refine (mul_le_of_le_one_left (by linarith only [hh]) hb).trans ?_
  linarith only [hh]

end Landau
