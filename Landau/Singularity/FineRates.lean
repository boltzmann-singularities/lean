module

public import Landau.Singularity.CoefficientBound
public import Landau.Data.LocalY

/-!
# Rate arithmetic for two spatial derivatives

For the proof of `eq:fine`, §4.4, the Leibniz splits between A and Y²g
have three possible spatial orders, and the pure Z derivatives do not
affect the rates. The mixed split uses the square bound
`Lambda_sq_le`. We retain the separate width and time contributions
in `fineRate` for the subsequent time integration.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Landau.Singularity

/-- Rate of the differentiated equation when there are two spatial derivatives. -/
def fineRate (s : ℝ) (v : Vel) : ℝ :=
  Lambda s * D (bracket v) ^ 2 + s⁻¹ * Lambda s ^ 3

/-- Strict positivity of the rate. -/
theorem fineRate_pos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel) : 0 < fineRate s v := by
  have h := zero_lt_one.trans_le (Kernel.one_le_Lambda hs)
  have hp := hs.1
  unfold fineRate
  positivity

/-- A logarithm is dominated by the reciprocal time. -/
theorem Lambda_le_inv {s : ℝ} (hs : 0 < s) : Lambda s ≤ s⁻¹ := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at h
  rw [Lambda, log_div (exp_pos 1).ne' hs.ne', log_exp]
  linarith

/-- The square of the half-power loss is exactly the full inverse time. -/
theorem half_sq {s : ℝ} (hs : 0 < s) : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
  rw [← rpow_mul_natCast hs.le]
  norm_num [Real.rpow_neg_one]

/-- A logarithm also fits the inverse square root of the remaining time. -/
theorem Lambda_le_half {s : ℝ} (hs : 0 < s) :
    Lambda s ≤ 2 * s ^ (-(1 / 2 : ℝ)) := by
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hs (-(1 / 2 : ℝ)))
  rw [log_rpow hs] at h
  rw [Lambda, log_div (exp_pos 1).ne' hs.ne', log_exp]
  linarith

/-- Explicit square-log majorant, uniform up to the focus. -/
theorem Lambda_sq_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Lambda s ^ 2 ≤ 4 * s⁻¹ := by
  have h := pow_le_pow_left₀ (zero_le_one.trans (Kernel.one_le_Lambda hs)) (Lambda_le_half hs.1) 2
  rwa [mul_pow, half_sq hs.1, show (2 : ℝ) ^ 2 = 4 by norm_num] at h

/-- The paper's mixed-product bound before integration. -/
theorem mixed_growth {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel) :
    (s ^ (-(1 / 2 : ℝ)) + Lambda s ^ 3) * (D (bracket v) + Lambda s ^ 2) ≤
      12 * fineRate s v := by
  have hl := Kernel.one_le_Lambda hs
  have hl' := zero_lt_one.trans_le hl
  have h₁ := hs.1
  have hd : D (bracket v) ^ 2 ≤ Lambda s * D (bracket v) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hl
  have he := le_mul_of_one_le_right (inv_nonneg.mpr hs.1.le) (one_le_pow₀ hl (n := 3))
  have h₂ : s ^ (-(1 / 2 : ℝ)) * D (bracket v) ≤ fineRate s v := by
    unfold fineRate
    nlinarith only [hd, he, half_sq hs.1, sq_nonneg (s ^ (-(1 / 2 : ℝ)) - D (bracket v)),
      sq_nonneg (D (bracket v)), inv_nonneg.mpr hs.1.le]
  have h₃ : s ^ (-(1 / 2 : ℝ)) * Lambda s ^ 2 ≤ s⁻¹ * Lambda s ^ 3 := by
    apply mul_le_mul _ (pow_le_pow_right₀ hl (by decide)) (sq_nonneg _) (by positivity)
    rw [rpow_neg h₁.le, ← sqrt_eq_rpow]
    exact inv_anti₀ h₁ (le_sqrt_of_sq_le (by nlinarith [hs.2]))
  have h₄ : Lambda s ^ 5 ≤ 4 * (s⁻¹ * Lambda s ^ 3) := by
    convert mul_le_mul_of_nonneg_right (Lambda_sq_le hs) (pow_pos hl' 3).le using 1 <;> ring
  have h₅ : Lambda s ^ 3 * D (bracket v) ≤
      Lambda s * D (bracket v) ^ 2 + Lambda s ^ 5 := by
    have h := mul_nonneg hl'.le (sq_nonneg (D (bracket v) - Lambda s ^ 2))
    nlinarith only [h, mul_nonneg hl'.le (sq_nonneg (D (bracket v))), pow_nonneg hl'.le 5]
  have h₆ : 0 ≤ Lambda s * D (bracket v) ^ 2 := by positivity
  have h₇ : 0 ≤ s⁻¹ * Lambda s ^ 3 := by positivity
  unfold fineRate at *
  linarith only [h₂, h₃, h₄, h₅, h₆, h₇]

/-- Uniform bound for all three derivative splits of the diffusive term. -/
theorem coeff_growth_product {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel)
    {j k : ℕ} (hjk : j + k = 2) :
    coeffRate j s * localGrowth k s v ≤ 12 * fineRate s v := by
  have hl := zero_lt_one.trans_le (Kernel.one_le_Lambda hs)
  have hp := hs.1
  have hf := fineRate_pos hs v
  rcases (show j = 0 ∧ k = 2 ∨ j = 1 ∧ k = 1 ∨ j = 2 ∧ k = 0 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine le_trans ?_ (le_mul_of_one_le_left hf.le (by norm_num : (1 : ℝ) ≤ 12))
    norm_num [coeffRate, localGrowth, fineRate]
    exact le_of_eq (by ring)
  · simpa only [coeffRate, localGrowth, one_ne_zero, ↓reduceIte, Nat.sub_self,
      pow_zero, inv_one, one_mul, pow_one] using (mixed_growth hs v)
  · refine le_trans ?_ (le_mul_of_one_le_left hf.le (by norm_num : (1 : ℝ) ≤ 12))
    norm_num [coeffRate, localGrowth, fineRate]
    positivity

/-- Rate of a single second derivative in the reaction term. -/
theorem localGrowth_two_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel) :
    localGrowth 2 s v ≤ fineRate s v := by
  have hl := Kernel.one_le_Lambda hs
  norm_num [localGrowth, fineRate]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hl)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (inv_nonneg.mpr hs.1.le))

/-- Uniform estimate over all derivative splits in the reaction term. -/
theorem reaction_growth_product {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (v : Vel)
    {j k : ℕ} (hjk : j + k = 2) :
    localGrowth j s v * localGrowth k s v ≤ 12 * fineRate s v := by
  have h := (localGrowth_two_le hs v).trans
    (le_mul_of_one_le_left (fineRate_pos hs v).le (by norm_num : (1 : ℝ) ≤ 12))
  have hz : localGrowth 0 s v = 1 := rfl
  rcases (show j = 0 ∧ k = 2 ∨ j = 1 ∧ k = 1 ∨ j = 2 ∧ k = 0 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rwa [hz, one_mul]
  · have hl := Kernel.one_le_Lambda hs
    have h₁ : Lambda s ^ 4 ≤ s⁻¹ * Lambda s ^ 3 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (Lambda_le_inv hs.1) (pow_nonneg (zero_le_one.trans hl) _)
    have h₂ := le_mul_of_one_le_left (sq_nonneg (D (bracket v))) hl
    have h₃ : 0 ≤ Lambda s ^ 4 := by positivity
    norm_num [localGrowth, fineRate]
    nlinarith only [h₁, h₂, h₃, sq_nonneg (D (bracket v)),
      sq_nonneg (D (bracket v) - Lambda s ^ 2)]
  · rwa [hz, mul_one]

end Landau.Singularity
