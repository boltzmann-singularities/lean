module

public import Landau.Numeric.Kernel
import Landau.Data.Radial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Velocity gain for the differentiated partner

In the quantitative low-order argument we avoid bounding derivatives
of a smooth splitting function. Instead we strengthen the partner
term of the scalar estimate. Multiplying the integral with two factors
of D by the outgoing velocity bracket produces a mass integral and
the integral with three factors of D. Interpolating with the ordinary
estimate recovers the full rate in (3.2).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau.Numeric

open Kernel

variable {s : ℝ}

/-- After the two-derivative cancellation the remaining spatial profile
fits inside the radial majorant of width s⁻¹. -/
theorem scaled_profile {y v u : Vel} (hs : 0 < s) (hu : u ≠ s⁻¹ • y) :
    s ^ 3 * (P (y - s • u) (v - u) * D (bracket (v - u)) ^ 2) ≤
      s⁻¹ * wide s⁻¹ ‖s⁻¹ • y - u‖ := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hu.symm)
  have hm := inv_pos.mpr hs
  have hD := (one_le_bracket (v - u)).trans (le_D (bracket_pos _).le)
  have hz : ‖s⁻¹ • y - u‖ ≤ s⁻¹ * ‖arg s y v u‖ := by
    rw [le_inv_mul_iff₀ hs, norm_arg hs]
    exact le_mul_of_one_le_left (by positivity) hD
  have he : 1 * ‖s⁻¹ • y - u‖ ^ 2 ≤ s⁻¹ ^ 2 * (1 + ‖arg s y v u‖ ^ 2) := by
    rw [one_mul]
    refine (pow_le_pow_left₀ hd.le hz 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  have hb : P (y - s • u) (v - u) * D (bracket (v - u)) ^ 2 ≤ 1 * Phi (arg s y v u) := by
    refine (mul_le_mul_of_nonneg_right (P_le_B_mul_Phi _ _) (sq_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (B_mul_D_sq_le_one (bracket_pos _)) (Phi_pos _).le
  refine (mul_le_mul_of_nonneg_left (hb.trans (wide_high hm hd (sq_nonneg _) hz he))
    (pow_nonneg hs.le 3)).trans_eq ?_
  field_simp

/-- An extra outgoing bracket in the scalar estimate with two D weights
costs at most the inverse cube of the remaining time. -/
theorem scaled_H2_velocity (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    s ^ 3 * bracket v * (∫ u, coulomb s y v u * D (bracket (v - u)) ^ 2) ≤ 72 * π := by
  have hs₀ := hs.1
  have hm := inv_pos.mpr hs₀
  have hf := ((wide_bound hm).shift (s⁻¹ • y)).mul hm.le
  have hg := (weighted_bound hs₀ y v (by decide : (3 : ℕ) ∈ Icc 1 3)).mul
    (by positivity : 0 ≤ 2 * s ^ 3)
  have hi := coulomb_D_integrable hs₀ y v (by decide : (2 : ℕ) ≤ 3)
  rw [← integral_const_mul]
  refine (integral_mono_ae (hi.const_mul _) (hf.add hg).integrable ?_).trans
    ((hf.add hg).le.trans ?_)
  · filter_upwards [volume.ae_ne (s⁻¹ • y)] with u hu
    have h := mul_le_mul_of_nonneg_left (bracket_mul_coulomb_le s y v u)
      (by positivity : 0 ≤ s ^ 3 * D (bracket (v - u)) ^ 2)
    linarith only [h, scaled_profile (v := v) hs₀ hu]
  · have hm' : s⁻¹ * (8 * π / s⁻¹) = 8 * π := by field_simp
    have h₃ : s ^ 3 * Hstar 3 s ≤ 1 := by
      rw [pow_succ', mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (Hstar_pos 3 s).le) hs.2).trans
        (sq_mul_Hstar_three_le hs)
    linarith only [hm', mul_le_mul_of_nonneg_right h₃ Real.pi_pos.le]

/-- Interpolating against the unweighted estimate costs only half a
power of the outgoing velocity and half a power of the remaining time. -/
theorem scaled_H2_gain (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    s ^ 2 * (∫ u, coulomb s y v u * D (bracket (v - u)) ^ 2) ≤
      72 * π * (√(bracket v))⁻¹ * (√s)⁻¹ := by
  let T := ∫ u, coulomb s y v u * D (bracket (v - u)) ^ 2
  have hs₀ := hs.1
  have hR := bracket_pos v
  have hT : 0 ≤ T := integral_nonneg fun u =>
    mul_nonneg (coulomb_nonneg s y v u) (sq_nonneg _)
  have h₁ : s ^ 2 * T ≤ 32 * π := by
    refine (mul_le_mul_of_nonneg_left
      (weighted_bound hs₀ y v (by decide : (2 : ℕ) ∈ Icc 1 3)).le (sq_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (sq_mul_Hstar_two_le hs) Real.pi_pos.le]
  have h₂ : s ^ 3 * bracket v * T ≤ 72 * π := scaled_H2_velocity hs y v
  rw [mul_assoc (72 * π), ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (√(bracket v) * √s) 1 with h | h
  · exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hT) h).trans
      (h₁.trans (by linarith [Real.pi_pos]))
  · calc
      _ ≤ s ^ 2 * T * (√(bracket v) * √s) ^ 2 := mul_le_mul_of_nonneg_left
        (le_self_pow₀ h (by decide)) (mul_nonneg (sq_nonneg _) hT)
      _ = s ^ 3 * bracket v * T := by
        rw [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hs₀.le]
        ring
      _ ≤ _ := h₂

private theorem partner_integral_le (hs : 0 < s) (y v : Vel) :
    (∫ u, coulomb s y v u * lam s (y - s • u) (v - u) ^ 2) ≤
      2 * potential s y v + 2 * (s ^ 2 * (∫ u, coulomb s y v u * D (bracket (v - u)) ^ 2)) := by
  have hi := (coulomb_integrable hs y v).const_mul 2
  have hj := (coulomb_D_integrable hs y v (by decide : (2 : ℕ) ≤ 3)).const_mul (2 * s ^ 2)
  refine (integral_mono (coulomb_weight_integrable hs y v) (hi.add hj) ?_).trans_eq ?_
  · intro u
    simp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (lam_sq_le hs.le (y - s • u) (v - u))
      (coulomb_nonneg s y v u)).trans_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, integral_const_mul, potential, mul_assoc 2]

/-- The local and incoming costs together obey the full rate in (3.2).
This extends the velocity gain in (2.3) to the incoming integral. -/
theorem kernel_total_rate_le (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    lam s y v ^ 2 * potential s y v +
      (∫ u, coulomb s y v u * lam s (y - s • u) (v - u) ^ 2) ≤ 10 ^ 12 * Rate s v := by
  have hs₀ := hs.1
  have hR := bracket_pos v
  have hL := zero_le_one.trans (one_le_Lambda hs)
  rw [Rate, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 10 ^ 12)]
  refine le_min ((kernel_quarter_le hs y v).trans
    (mul_le_mul_of_nonneg_right (kernelConstant_le.trans (by norm_num)) (by positivity))) ?_
  have h := kernel_velocity_le hs y v
  rw [Real.rpow_neg hR.le, Real.rpow_neg hs₀.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h ⊢
  have ha : potential s y v ≤ lam s y v ^ 2 * potential s y v :=
    le_mul_of_one_le_left (potential_nonneg _ _ _) (one_le_pow₀ (one_le_lam hs₀.le _ _))
  have hb : 72 * π * (√(bracket v))⁻¹ * (√s)⁻¹ ≤
      72 * π * (√(bracket v))⁻¹ * (1 + (√s)⁻¹) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hc : 3 * kernelConstant + 144 * π ≤ 10 ^ 12 := by
    linarith [kernelConstant_le, Real.pi_lt_four]
  have hd := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (√(bracket v))⁻¹ * (1 + (√s)⁻¹))
  linarith only [h, ha, hb, hd, partner_integral_le hs₀ y v, scaled_H2_gain hs y v]

end Landau.Numeric
