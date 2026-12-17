module

public import Landau.Kernel.Potential

/-!
# Paying for two velocity derivatives

The remaining factor in §2 (`eq:kernel`) is `lam s y v ^ 2`. If
`‖y‖ < s`, velocities of bracket at least R/4 are controlled by the
third differentiated incoming profile. Smaller velocities are separated
from v and from the spatial centre. Their contribution is bounded by
an integrable inverse fourth power times R⁻¹ᐟ². This argument covers
R near one as well, since then the second region is empty.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau.Kernel

/-- The logarithmic growth of D² loses at most half a power of the radius. -/
theorem D_square_gain {r : ℝ} (hr : 1 ≤ r) :
    D r ^ 2 / r ^ 3 ≤ √(L 1) / √r := by
  have h : 0 < r := zero_lt_one.trans_le hr
  have hL : L r ≤ r * L 1 := by simpa using L_mul_upper zero_le_one hr
  have hs := Real.sqrt_le_sqrt hL
  rw [Real.sqrt_mul h.le] at hs
  rw [D, mul_pow, quarter_sq h.le]
  field_simp
  have ht := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg r)
  rw [← mul_assoc, Real.mul_self_sqrt h.le] at ht
  linarith

/-- Estimate the ratio of two derivative scales in the large partner region. -/
theorem near_ratio {r t : ℝ} (hr : 1 ≤ r) (ht : 0 < t) (h : r ≤ 4 * t) :
    D r ^ 2 ≤ 16 ^ 3 / √r * D t ^ 3 := by
  have hp := zero_lt_one.trans_le hr
  have hD := D_pos hp
  have ha := D_le_sixteen_mul hp ht h
  have hb : √r ≤ D r :=
    (Real.sqrt_le_left hp.le |>.mpr (by nlinarith)).trans (le_D hp.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ D r ^ 2 * D r := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = D r ^ 3 := by ring
    _ ≤ (16 * D t) ^ 3 := pow_le_pow_left₀ hD.le ha 3
    _ = _ := mul_pow _ _ _

/-- The far partner region lies at least R/2 away from the velocity v. -/
theorem far_velocity {u v : Vel} (hr : 4 * bracket (v - u) < bracket v) :
    bracket v / 2 ≤ ‖u‖ := by
  have h := norm_add_le (v - u) u
  rw [sub_add_cancel] at h
  linarith [bracket_le_one_add_norm v, norm_le_bracket (v - u), one_le_bracket (v - u)]

/-- In the far region the moving coordinate is separated from zero. -/
theorem far_space {s : ℝ} (hs : 0 < s) {u v y : Vel} (hy : ‖y‖ < s)
    (hr : 4 * bracket (v - u) < bracket v) :
    s * bracket v / 4 ≤ ‖y - s • u‖ := by
  have h := norm_sub_norm_le (s • u) y
  rw [norm_smul, Real.norm_of_nonneg hs.le, norm_sub_rev] at h
  have hb : 1 ≤ bracket v / 4 := by linarith [one_le_bracket (v - u)]
  linarith [mul_le_mul_of_nonneg_left hb hs.le,
    mul_le_mul_of_nonneg_left (far_velocity hr) hs.le]

/-- The spatial factor supplies an inverse square in the far region. -/
theorem far_phi {s : ℝ} (hs : 0 < s) {u v y : Vel} (hy : ‖y‖ < s)
    (hr : 4 * bracket (v - u) < bracket v) :
    Phi (arg s y v u) ≤ 1 / (bracket (v - u) * (s * bracket v / 4)) ^ 2 := by
  have hR := bracket_pos v
  have hw := bracket_pos (v - u)
  have h : bracket (v - u) * (s * bracket v / 4) ≤ ‖arg s y v u‖ := by
    rw [arg, norm_smul, Real.norm_of_nonneg (D_pos hw).le]
    exact mul_le_mul (le_D hw.le) (far_space hs hy hr) (by positivity) (D_pos hw).le
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans
    ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide : (5 : ℕ) ≠ 0)))

/-- The bracket inverse fourth power is bounded by the integrable radial majorant. -/
theorem inv_four_le_wide {w : Vel} (hw : w ≠ 0) :
    1 / bracket w ^ 4 ≤ wide 1 ‖w‖ := by
  have hn := norm_pos_iff.mpr hw
  have hh : 0 < max ‖w‖ 1 := lt_max_of_lt_right zero_lt_one
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h := norm_le_bracket w
  have h' := max_le h (one_le_bracket w)
  exact (mul_le_mul (pow_le_pow_left₀ hn.le h 2)
    (pow_le_pow_left₀ hh.le h' 2) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

/-- Majorant of the differentiated potential in the far region. -/
theorem far_bound {s : ℝ} (hs : 0 < s) {y v u : Vel} (hy : ‖y‖ < s) (hu : u ≠ v)
    (hr : 4 * bracket (v - u) < bracket v) :
    (s * D (bracket v)) ^ 2 * coulomb s y v u ≤
      32 * √(L 1) / √(bracket v) * wide 1 ‖v - u‖ := by
  have hR := bracket_pos v
  have hw := bracket_pos (v - u)
  have hu' := far_velocity hr
  have hb := (P_le_B_mul_Phi (y - s • u) (v - u)).trans
    (mul_le_mul (B_le_inv_sq hw) (far_phi hs hy hr) (Phi_pos _).le (by positivity))
  have hi := mul_le_mul (inv_anti₀ (by positivity) hu') hb (P_pos _ _).le (by positivity)
  calc
    _ ≤ (s * D (bracket v)) ^ 2 * ((bracket v / 2)⁻¹ *
        (1 / bracket (v - u) ^ 2 * (1 / (bracket (v - u) * (s * bracket v / 4)) ^ 2))) :=
      mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = 32 * (D (bracket v) ^ 2 / bracket v ^ 3) * (1 / bracket (v - u) ^ 4) := by
      field_simp
      ring
    _ ≤ 32 * (√(L 1) / √(bracket v)) * wide 1 ‖v - u‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (D_square_gain (one_le_bracket v)) (by norm_num))
        (inv_four_le_wide (sub_ne_zero.mpr hu.symm)) (by positivity) (by positivity)
    _ = _ := by ring

/-- Pointwise majorant combining comparable and far partners. -/
theorem cost_bound {s : ℝ} (hs : 0 < s) {y v u : Vel} (hy : ‖y‖ < s) (hu : u ≠ v) :
    (s * D (bracket v)) ^ 2 * coulomb s y v u ≤
      16 ^ 3 * s ^ 2 / √(bracket v) * (coulomb s y v u * D (bracket (v - u)) ^ 3) +
      32 * √(L 1) / √(bracket v) * wide 1 ‖v - u‖ := by
  have hC := coulomb_nonneg s y v u
  have hD := D_pos (bracket_pos (v - u))
  rcases le_or_gt (bracket v) (4 * bracket (v - u)) with hr | hr
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (wide_nonneg _ _))
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (near_ratio (one_le_bracket v) (bracket_pos _) hr)
        (sq_nonneg s)) hC).trans_eq (by ring)
  · exact le_add_of_nonneg_of_le (by positivity) (far_bound hs hy hu hr)

/-- A numerical coefficient for the velocity-dependent cost. -/
def costConstant : ℝ := 16 ^ 3 * (32 * π) + 32 * √(L 1) * (8 * π)

/-- The cost coefficient is strictly positive. -/
theorem costConstant_pos : 0 < costConstant := by unfold costConstant; positivity

/-- In the region of spatial concentration, the two derivative costs are
controlled by a gain of one half power of the velocity bracket. -/
theorem cost_integral {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : Vel} (hy : ‖y‖ < s) (v : Vel) :
    (s * D (bracket v)) ^ 2 * potential s y v ≤ costConstant / √(bracket v) := by
  have hR := bracket_pos v
  have h₁ := (weighted_bound hs.1 y v (by decide : (3 : ℕ) ∈ Icc 1 3)).mul
    (by positivity : 0 ≤ 16 ^ 3 * s ^ 2 / √(bracket v))
  have h₂ := ((wide_bound zero_lt_one).shift v).mul
    (by positivity : 0 ≤ 32 * √(L 1) / √(bracket v))
  rw [potential, ← integral_const_mul]
  refine (integral_mono_ae ((coulomb_integrable hs.1 y v).const_mul _)
    (h₁.add h₂).integrable ?_).trans ((h₁.add h₂).le.trans ?_)
  · filter_upwards [volume.ae_ne v] with u hu
    exact cost_bound hs.1 hy hu
  · rw [costConstant]
    field_simp
    linarith [sq_mul_Hstar_three_le hs]

/-- The local derivative factor is absorbed by the sum of the undifferentiated
integral and the gain proved above. -/
theorem local_weighted {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    lam s y v ^ 2 * potential s y v ≤
      4 * potential s y v + 2 * costConstant / √(bracket v) := by
  have hI := potential_nonneg s y v
  have hp := zero_lt_one.trans_le (one_le_lam hs.1.le y v)
  have hC := costConstant_pos
  rcases le_or_gt s ‖y‖ with hy | hy
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hp.le (lam_le_two_of_le_norm hy v) 2).trans_eq
        (by norm_num : (2 : ℝ) ^ 2 = 4)) hI) (by positivity)
  · have h : lam s y v ≤ 1 + s * D (bracket v) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (zeta_le_D y v) hs.1.le)
    have h' : lam s y v ^ 2 ≤ 2 + 2 * (s * D (bracket v)) ^ 2 :=
      (pow_le_pow_left₀ hp.le h 2).trans (by nlinarith [sq_nonneg (s * D (bracket v) - 1)])
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right h' hI, cost_integral hs hy v]

end Landau.Kernel
