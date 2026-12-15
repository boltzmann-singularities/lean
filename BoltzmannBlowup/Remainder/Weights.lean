module

public import BoltzmannBlowup.Remainder.Limit
public import BoltzmannBlowup.Data.Analytic
public import BoltzmannBlowup.Collision.Geometry

/-!
# The two deflection regions in (2.8), `eq:remainder`

Choose the faster outgoing particle before doing the time integral. For
a small deflection both outgoing profiles are comparable to the incoming
ones. For a large deflection it is the extra Gaussian in the datum
which gives decay. We keep the width evaluated at the smaller radius
R/√2, so no comparison constant for that width is needed.

Main declarations `free_concentration`, `fast_width` and `fast_width_pos`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace BoltzmannBlowup

/-- The critical tail can grow by at most a factor 32 when the bracket
is reduced by a factor two. The same constant works for all kernels. -/
theorem profile_doubling (k : Kernel) {u v : Vel} (h : bracket v ≤ 2 * bracket u) :
    profile k u ≤ 32 * profile k v := by
  have hu := bracket_pos u
  have hv := bracket_pos v
  have hlu := profile_log_pos u
  have hlv := profile_log_pos v
  have hp : 0 ≤ degree k := by unfold degree; linarith [k.nonneg]
  have hq : degree k ≤ 4 := by unfold degree; linarith [k.le_one]
  have hpw : bracket v ^ degree k ≤ 16 * bracket u ^ degree k := by
    refine (Real.rpow_le_rpow hv.le h hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hu.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq).trans
      (by norm_num)
  have hl : log (exp 1 + bracket v) ≤ 2 * log (exp 1 + bracket u) := by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
    have he := Real.one_lt_exp_iff.mpr zero_lt_one
    apply Real.log_le_log (by positivity)
    nlinarith only [h, he, mul_le_mul_of_nonneg_right he.le hu.le, sq_nonneg (bracket u)]
  have hlpw : log (exp 1 + bracket v) ^ (9/10 : ℝ) ≤
      2 * log (exp 1 + bracket u) ^ (9/10 : ℝ) := by
    refine (Real.rpow_le_rpow hlv.le hl (by norm_num : (0:ℝ) ≤ 9/10)).trans ?_
    rw [Real.mul_rpow (by norm_num) hlu.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (9/10:ℝ) ≤ 1)
  unfold profile
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_one]
  exact (mul_le_mul hpw hlpw (by positivity) (by positivity)).trans_eq (by ring)

/-- The faster outgoing bracket is large by energy conservation. -/
theorem fast_outgoing_bracket {v w z y : Vel}
    (he : ‖z‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2)
    (hf : bracket y ≤ bracket z) : bracket v / √2 ≤ bracket z := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < √2)]
  apply le_of_sq_le_sq _ (mul_nonneg (bracket_pos _).le (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ (bracket_pos _).le hf 2
  rw [bracket_sq, bracket_sq] at hh
  rw [mul_pow, Real.sq_sqrt (by norm_num), bracket_sq, bracket_sq]
  linarith only [he, hh, sq_nonneg ‖w‖]

/-- In the small deflection region the angular quotient is bounded
by the integrand of `eq:tail`, including its logarithm. -/
theorem deflection_profiles (k : Kernel) {v w z y : Vel} {δ : ℝ}
    (hδ : 0 < δ) (hd : δ < 1/4) (hw : δ * bracket v ≤ ‖w‖)
    (hf : bracket v / √2 ≤ bracket z) (hz : ‖v - z‖ < δ * ‖v - w‖ / 4)
    (hm : v + w = z + y) :
    profile k z * profile k y ≤ 1024 * profile k w * profile k v := by
  have h₁ : bracket v ≤ 2 * bracket z := by
    have ha := (div_le_iff₀ (by positivity : (0:ℝ) < √2)).mp hf
    have hb : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [mul_comm 2]
    exact ha.trans (mul_le_mul_of_nonneg_left hb (bracket_pos _).le)
  have h₂ : bracket w ≤ 2 * bracket y := by
    have hw' := small_deflection hδ hd hw hz hm
    have hy : ‖w‖ ≤ 2 * ‖y‖ := by
      have ha : ‖w‖ ≤ ‖y‖ + ‖y - w‖ := by simpa using norm_sub_le y (y-w)
      linarith only [ha, hw']
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (bracket_pos _).le)
    rw [mul_pow, bracket_sq, bracket_sq]
    linarith only [pow_le_pow_left₀ (norm_nonneg w) hy 2]
  exact (mul_le_mul (profile_doubling k h₁) (profile_doubling k h₂)
    (profile_pos _ _).le (mul_nonneg (by norm_num) (profile_pos _ _).le)).trans_eq (by ring)

/-- The datum contains this additional Gaussian after extracting W. -/
def concentration (k : Kernel) (s : ℝ) (x z : Vel) : ℝ :=
  Real.exp (-(width k z ^ 2 * ‖focusY s x z‖ ^ 2))

/-- The extra localisation is a factor in [0,1]. -/
theorem concentration_mem (k : Kernel) (s : ℝ) (x z : Vel) :
    concentration k s x z ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

/-- Factorisation of the free part at an arbitrary outgoing velocity. -/
theorem free_concentration (k : Kernel) (d s : ℝ) (x z : Vel) :
    free k d s x z = d * concentration k s x z * envelope k s x z := by
  have h : x - s • z + z = focusY s x z := by unfold focusY; module
  rw [free, datum, h, concentration, envelope, mul_mul_mul_comm d,
    ← Real.exp_add]
  congr 2
  ring

/-- Lower bound on the width in the fast outgoing region. -/
theorem fast_width (k : Kernel) {R : ℝ} {z : Vel} (hR : 0 < R)
    (hz : R / √2 ≤ bracket z) : radialWidth k (R / √2) ≤ width k z := by
  have he : 0 ≤ widthExponent k := by unfold widthExponent; linarith [k.le_one]
  have hr : 0 < R / √2 := by positivity
  have hl : 0 < log (exp 1 + R / √2) :=
    Real.log_pos (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) hr.le)
  exact mul_le_mul (Real.rpow_le_rpow hr.le hz he)
    (Real.rpow_le_rpow hl.le (Real.log_le_log (by positivity) (add_le_add_right hz _))
      (by norm_num : (0:ℝ) ≤ 1/24)) (by positivity) (Real.rpow_nonneg (bracket_pos _).le _)

/-- Strict positivity of the smaller radial width. -/
theorem fast_width_pos (k : Kernel) {R : ℝ} (hR : 0 < R) :
    0 < radialWidth k (R / √2) := by
  have hl : 0 < log (exp 1 + R / √2) :=
    Real.log_pos (lt_add_of_lt_of_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) (by positivity))
  unfold radialWidth
  positivity

end BoltzmannBlowup
