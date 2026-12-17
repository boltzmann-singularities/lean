module

public import Landau.Hydro.Scale
public import Landau.Kernel.Conventions
public import Landau.Kernel.Log

/-!
# Sizes of differentiated incoming profiles

Algebra behind `eq:Hj` in §4 and the two estimates `eq:kernel` in §2.
We use the exact defining equation for `M`, also when `M < 1`.
The three weights simplify to `M / √L`, `1 / (s √L)` and `M³`,
respectively.
-/

@[expose] public section
noncomputable section

open Set
open scoped Real

namespace Landau

/-- Hⱼ* is positive even when the velocity scale is less than one. -/
theorem Hstar_pos (j : ℕ) (s : ℝ) : 0 < Hstar j s :=
  div_pos (pow_pos (D_pos (M_pos s)) _) (Real.rpow_pos_of_pos (L_pos (M_pos s).le) _)

/-- Each additional derivative brings a factor D(M). -/
theorem Hstar_succ (j : ℕ) (s : ℝ) : Hstar (j + 1) s = D (M s) * Hstar j s := by
  rw [Hstar, Hstar, pow_succ', mul_div_assoc]

/-- Comparison of the size at orders differing by a natural number. -/
theorem Hstar_add (i j : ℕ) (s : ℝ) : Hstar (i + j) s = D (M s) ^ j * Hstar i s := by
  rw [Hstar, Hstar, add_comm i, pow_add, mul_div_assoc]

namespace Kernel

/-- Cubing the quarter-power logarithm yields the amplitude denominator. -/
theorem quarter_cube {r : ℝ} (hr : 0 ≤ r) :
    (L r ^ (1 / 4 : ℝ)) ^ 3 = L r ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_mul_natCast (L_pos hr).le]
  norm_num

/-- Squaring the quarter-power logarithm yields the square root. -/
theorem quarter_sq {r : ℝ} (hr : 0 ≤ r) :
    (L r ^ (1 / 4 : ℝ)) ^ 2 = √(L r) := by
  rw [← Real.rpow_mul_natCast (L_pos hr).le, Real.sqrt_eq_rpow]
  norm_num

/-- One spatial derivative of the amplitude costs the inverse square root of L. -/
theorem B_mul_D {r : ℝ} (hr : 0 < r) : B r * D r = 1 / (r * √(L r)) := by
  have := L_pos hr.le
  rw [B, D, ← quarter_cube hr.le, ← quarter_sq hr.le]
  field_simp

/-- At order three, the logarithmic factors cancel exactly. -/
theorem B_mul_D_cube {r : ℝ} (hr : 0 < r) : B r * D r ^ 3 = r := by
  have := L_pos hr.le
  rw [B, D, ← quarter_cube hr.le]
  field_simp

/-- The bracket logarithm can be discarded in an upper bound for B. -/
theorem B_le_inv_sq {r : ℝ} (hr : 0 < r) : B r ≤ 1 / r ^ 2 :=
  one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow (one_le_L hr.le) (by norm_num)))

end Kernel

/-- The first derivative has a logarithmic saving over M. -/
theorem Hstar_one (s : ℝ) : Hstar 1 s = M s / √(L (M s)) := by
  have hm := M_pos s
  have := L_pos hm.le
  rw [Hstar, D, pow_one, ← Kernel.quarter_cube hm.le, ← Kernel.quarter_sq hm.le]
  field_simp

/-- The time singularity of the second derivative in `eq:Hj`. -/
theorem Hstar_two {s : ℝ} (hs : 0 < s) :
    Hstar 2 s = 1 / (s * √(L (M s))) := by
  have h := M_spec hs
  have := L_pos (M_pos s).le
  rw [Hstar_succ, Hstar_one]
  field_simp
  linarith

/-- The exact expression for the third derivative scale in `eq:Hj`. -/
theorem Hstar_three (s : ℝ) : Hstar 3 s = M s ^ 3 := by
  have hm := M_pos s
  have := L_pos hm.le
  rw [Hstar, D, ← Kernel.quarter_cube hm.le]
  field_simp

/-- The velocity scale is bounded by the inverse square root of the remaining time. -/
theorem M_le_inv_sqrt {s : ℝ} (hs : 0 < s) : M s ≤ (√s)⁻¹ := by
  have hm := M_pos s
  have h : s * M s * M s ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_D hm.le) (mul_nonneg hs.le hm.le)).trans_eq (M_spec hs)
  have hsq : (M s * √s) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hs.le]
    linarith
  rw [← one_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- A bound for the first differentiated profile, uniform in s. -/
theorem Hstar_one_le_M (s : ℝ) : Hstar 1 s ≤ M s := by
  rw [Hstar_one]
  exact div_le_self (M_pos s).le (Real.one_le_sqrt.mpr (one_le_L (M_pos s).le))

/-- The estimate for H₁* following `eq:Hj`. -/
theorem Hstar_one_le {s : ℝ} (hs : 0 < s) :
    Hstar 1 s ≤ s ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  exact (Hstar_one_le_M s).trans (M_le_inv_sqrt hs)

namespace Kernel

/-- Λ dominates one on the full time interval. -/
theorem one_le_Lambda {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : 1 ≤ Lambda s := by
  have h := Real.log_le_log (Real.exp_pos 1)
    (le_div_self (Real.exp_pos 1).le hs.1 hs.2)
  rwa [Real.log_exp] at h

/-- Two scaled derivatives of the incoming profile have bounded cost. -/
theorem sq_mul_Hstar_two_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ^ 2 * Hstar 2 s ≤ 1 := by
  have hs₀ := hs.1
  have h := Real.one_le_sqrt.mpr (one_le_L (M_pos s).le)
  have := L_pos (M_pos s).le
  rw [Hstar_two hs₀]
  field_simp
  exact hs.2.trans h

/-- The two scaled derivatives also pay for one more factor of D. -/
theorem sq_mul_Hstar_three_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ^ 2 * Hstar 3 s ≤ 1 := by
  have hs₀ := hs.1
  have h : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs.2
  rw [Hstar_three]
  calc
    _ ≤ s ^ 2 * (√s)⁻¹ ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (M_pos s).le (M_le_inv_sqrt hs₀) 3) (sq_nonneg _)
    _ = √s := by
      have hsq := Real.sq_sqrt hs₀.le
      have hpos : 0 < √s := by positivity
      field_simp
      rw [show (√s) ^ 4 = ((√s) ^ 2) ^ 2 by ring, hsq]
    _ ≤ 1 := h

/-- The logarithm at the critical velocity is bounded by twice the temporal loss. -/
theorem L_M_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : L (M s) ≤ 2 * Lambda s := by
  have hs₀ := hs.1
  have hm := M_pos s
  have h : s ≤ √s := Real.le_sqrt_of_sq_le (by nlinarith [hs.2])
  have hc : M s ≤ Real.exp 1 / s := by
    refine (M_le_inv_sqrt hs₀).trans ?_
    rw [← one_div]
    exact div_le_div₀ (Real.exp_pos 1).le (by linarith [Real.add_one_le_exp 1]) hs₀ h
  have hd := le_div_self (Real.exp_pos 1).le hs₀ hs.2
  calc
    _ ≤ Real.log (2 * (Real.exp 1 / s)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Lambda s := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 2 * Lambda s := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), one_le_Lambda hs]

/-- Quarter-power version of the temporal logarithm comparison. -/
theorem L_M_quarter_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    L (M s) ^ (1 / 4 : ℝ) ≤ 2 * Lambda s ^ (1 / 4 : ℝ) := by
  have hl := zero_le_one.trans (one_le_Lambda hs)
  have h := Real.rpow_le_rpow (L_pos (M_pos s).le).le (L_M_le hs)
    (by norm_num : 0 ≤ (1 / 4 : ℝ))
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hl] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl _))
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

/-- The reciprocal width changes by at most a fixed factor over comparable radii. -/
theorem D_le_sixteen_mul {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : r ≤ 4 * t) :
    D r ≤ 16 * D t := by
  have hlog := (L_strictMonoOn.monotoneOn hr.le (by positivity : 0 ≤ 4 * t) h).trans
    (L_mul_upper ht.le (by norm_num))
  have hpow := Real.rpow_le_rpow (L_pos hr.le).le hlog (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (L_pos ht.le).le] at hpow
  have hc : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have h' := hpow.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (L_pos ht.le).le _))
  exact (mul_le_mul h h' (Real.rpow_nonneg (L_pos hr.le).le _) (by positivity)).trans_eq (by
    unfold D
    ring)

end Kernel
end Landau
