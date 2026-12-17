module

public import Landau.Numeric.Norm
public import Landau.Data.EntropyLog

/-!
# Numerical energy and entropy weights

Section 1.2 and §4.1, (1.2) (`eq:data`). The scaled spatial integral
is bounded by six and the velocity integral by 128. A single copy of
the moving spatial bracket can be absorbed by the exponential with
constant one, which also gives a bound for the entropy weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Landau.Numeric

/-- A jointly integrable product retaining both velocity localisation
and the spatial concentration scale. -/
def energyEnvelope (q : Phase) : ℝ :=
  bracket q.2 ^ 2 * B (bracket q.2) * Phi (D (bracket q.2) • q.1)

private theorem energyFactor_measurable :
    Measurable (fun v : Vel => bracket v ^ 2 * B (bracket v)) := by
  unfold B L bracket
  fun_prop

private theorem energyFactor_nonneg (v : Vel) : 0 ≤ bracket v ^ 2 * B (bracket v) :=
  mul_nonneg (sq_nonneg _) (B_pos (bracket_pos v)).le

/-- Absolute integrability of the majorant for both weights. -/
theorem integrable_energyEnvelope : Integrable energyEnvelope (volume.prod volume) :=
  integrable_scaled_Phi energyFactor_measurable energyFactor_nonneg integrable_energy_weight

/-- Explicit phase integral bound before the spatial exponential. -/
theorem integral_energyEnvelope_le :
    (∫ q, energyEnvelope q ∂volume.prod volume) ≤ 768 :=
  (integral_scaled_Phi_le energyFactor_measurable energyFactor_nonneg integrable_energy_weight
    (by norm_num : (0 : ℝ) ≤ 128) integral_energy_weight_le).trans_eq (by norm_num)

/-- The energy weight from the conservation proof is bounded numerically. -/
theorem integral_energyWeight_le :
    (∫ q, Conservation.energyWeight q ∂volume.prod volume) ≤ 768 := by
  refine (integral_mono Conservation.integrable_energyWeight integrable_energyEnvelope ?_).trans
    integral_energyEnvelope_le
  intro q
  rw [Conservation.energyWeight, energyEnvelope, mul_assoc]
  have he := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket q.1))
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (mul_nonneg (B_pos (bracket_pos _)).le (Phi_pos _).le) he) (sq_nonneg _)

/-- The entropy weight even with the velocity factor for its flux is
controlled by two copies of the common energy envelope. -/
theorem entropyFluxWeight_le (q : Phase) :
    bracket q.2 * entropyWeight q ≤ 2 * energyEnvelope q := by
  have he := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (one_le_bracket q.1))
  have h₁ : bracket q.1 * exp (1 - bracket q.1) ≤ 1 := by
    rw [← neg_sub, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    simpa only [sub_add_cancel] using Real.add_one_le_exp (bracket q.1 - 1)
  have h₂ : bracket q.2 * exp (1 - bracket q.1) ≤ bracket q.2 :=
    mul_le_of_le_one_right (bracket_pos _).le he
  have h : (bracket q.1 + bracket q.2) * exp (1 - bracket q.1) ≤ 2 * bracket q.2 := by
    rw [add_mul, two_mul]
    exact add_le_add (h₁.trans (one_le_bracket _)) h₂
  have hp := mul_nonneg (B_pos (bracket_pos q.2)).le (Phi_pos (D (bracket q.2) • q.1)).le
  rw [entropyWeight, P, energyEnvelope, mul_left_comm (bracket q.1 + bracket q.2)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp)
    (bracket_pos _).le).trans_eq (by ring)

/-- The same pointwise majorant for the unweighted entropy test. -/
theorem entropyWeight_le (q : Phase) : entropyWeight q ≤ 2 * energyEnvelope q :=
  (le_mul_of_one_le_left
    (mul_nonneg (add_nonneg (bracket_pos _).le (bracket_pos _).le) (P_pos _ _).le)
    (one_le_bracket _)).trans (entropyFluxWeight_le q)

/-- Numerical bound for the integral appearing in the entropy rate. -/
theorem integral_entropyWeight_le : (∫ q, entropyWeight q ∂volume.prod volume) ≤ 1536 := by
  refine (integral_mono integrable_entropyWeight (integrable_energyEnvelope.const_mul 2)
    entropyWeight_le).trans ?_
  rw [integral_const_mul]
  linarith only [integral_energyEnvelope_le]

end Landau.Numeric
