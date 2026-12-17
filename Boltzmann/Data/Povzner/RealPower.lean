module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Tangent bounds for the real powers in §5

For the Povzner estimate preceding the proof of `eq:mom` (5.1) write
q = b / 2 > 1. The squared brackets are divided by the larger incoming
square, leaving a smaller square r in (0,1]. In `taylor`, the remainder
multiplied by r is at most a constant times r^min(q−1,1) times the square
of the displacement. This still vanishes as r decreases to zero when
the second derivative of the power is unbounded at zero.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner.RealMoment

/-- Exponent of the small factor left by angular cancellation. -/
def decay (q : ℝ) : ℝ := min (q - 1) 1

/-- A bound valid on both sides of the transition at q = 2. -/
def taylorConst (q : ℝ) : ℝ := q * (q - 1) * (2 : ℝ) ^ q

variable {q x y r : ℝ}

/-- The decay is strict for all moment orders greater than two. -/
theorem decay_pos (hq : 1 < q) : 0 < decay q :=
  lt_min (sub_pos.mpr hq) zero_lt_one

/-- Positivity of the bound on the remainder. -/
theorem taylorConst_pos (hq : 1 < q) : 0 < taylorConst q :=
  mul_pos (mul_pos (zero_lt_one.trans hq) (sub_pos.mpr hq))
    (Real.rpow_pos_of_pos (by norm_num) _)

private theorem scale_power (q : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ q * (1 + (y - x) / x) ^ q = y ^ q ∧
    x ^ q * (1 + q * ((y - x) / x)) = x ^ q + q * x ^ (q - 1) * (y - x) := by
  have he : 1 + (y - x) / x = y / x := by field_simp; ring
  constructor
  · rw [he, ← Real.mul_rpow hx.le (div_nonneg hy hx.le), mul_div_cancel₀ _ hx.ne']
  rw [Real.rpow_sub_one hx.ne']
  ring

/-- Lower tangent for a convex power, by Bernoulli's inequality. -/
theorem tangent_le (hq : 1 ≤ q) (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ q + q * x ^ (q - 1) * (y - x) ≤ y ^ q := by
  obtain ⟨hp, hl⟩ := scale_power q hx hy
  have hs : -1 ≤ (y - x) / x := (le_div_iff₀ hx).mpr (by linarith)
  rw [← hl, ← hp]
  exact mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add hs hq)
    (Real.rpow_nonneg hx.le _)

private theorem le_tangent (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 < x) (hy : 0 ≤ y) :
    y ^ q ≤ x ^ q + q * x ^ (q - 1) * (y - x) := by
  obtain ⟨hp, hl⟩ := scale_power q hx hy
  have hs : -1 ≤ (y - x) / x := (le_div_iff₀ hx).mpr (by linarith)
  rw [← hl, ← hp]
  exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self hs hq hq')
    (Real.rpow_nonneg hx.le _)

private theorem slope_bound (hq : 2 ≤ q) (hx : 0 ≤ x) (hy : 0 < y)
    (hxy : x ≤ y) (hy' : y ≤ 2) :
    q * (y ^ (q - 1) - x ^ (q - 1)) * (y - x) ≤ taylorConst q * (y - x) ^ 2 := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 ≤ q - 1 := by linarith
  have ht := tangent_le hq1 hy hx
  have he : y ^ (q - 1 - 1) ≤ (2 : ℝ) ^ q :=
    (Real.rpow_le_rpow hy.le hy' (by linarith : 0 ≤ q - 1 - 1)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h₁ : y ^ (q - 1) - x ^ (q - 1) ≤
      (q - 1) * (2 : ℝ) ^ q * (y - x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans hq1)) hd)
    linarith only [ht]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hq0) hd).trans_eq
    (by unfold taylorConst; ring)

private theorem large_power (hq : 2 ≤ q) (hx : 0 < x) (hx' : x ≤ 2)
    (hy : 0 < y) (hy' : y ≤ 2) :
    y ^ q - x ^ q - q * x ^ (q - 1) * (y - x) ≤ taylorConst q * (y - x) ^ 2 := by
  have ht := tangent_le (by linarith : 1 ≤ q) hy hx.le
  rcases le_total x y with h | h
  · linarith only [ht, slope_bound hq hx.le hy h hy']
  · linarith only [ht, slope_bound hq hy.le hx h hx']

private theorem small_power (hq : 1 < q) (hq' : q ≤ 2) (hx : 0 < x) (hy : 0 < y) :
    y ^ q - x ^ q - q * x ^ (q - 1) * (y - x) ≤
      (q - 1) * x ^ (q - 1 - 1) * (y - x) ^ 2 := by
  have ht := mul_le_mul_of_nonneg_right
    (le_tangent (sub_nonneg.mpr hq.le) (by linarith) hx hy.le) hy.le
  have hp {u : ℝ} (hu : 0 < u) (a : ℝ) : u ^ (a - 1) * u = u ^ a := by
    rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne']
  rw [hp hy] at ht
  rw [← hp hx q]
  rw [← hp hx (q - 1)] at ht ⊢
  linarith only [ht]

/-- A two-sided tangent estimate at every positive base x, with the lower
endpoint r only required for the base. The displaced argument y may be
arbitrarily close to zero. -/
theorem taylor (hq : 1 < q) (hr : 0 < r) (hrx : r ≤ x) (hx : x ≤ 2)
    (hy : 0 < y) (hy' : y ≤ 2) :
    0 ≤ y ^ q - x ^ q - q * x ^ (q - 1) * (y - x) ∧
    (y ^ q - x ^ q - q * x ^ (q - 1) * (y - x)) * r ≤
      taylorConst q * r ^ decay q * (y - x) ^ 2 := by
  have hx0 := hr.trans_le hrx
  refine ⟨by linarith only [tangent_le hq.le hx0 hy.le], ?_⟩
  rcases le_total 2 q with h | h
  · rw [decay, min_eq_right (by linarith : 1 ≤ q - 1), Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right (large_power h hx0 hx hy hy') hr.le).trans_eq (by ring)
  · have hs := mul_le_mul_of_nonneg_right (small_power hq h hx0 hy) hr.le
    have hq1 := sub_pos.mpr hq
    have hc : q - 1 ≤ taylorConst q := by
      have h₁ : q - 1 ≤ q * (q - 1) := le_mul_of_one_le_left hq1.le hq.le
      exact h₁.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by norm_num) (zero_lt_one.trans hq).le))
    have he := Real.rpow_le_rpow_of_nonpos hr hrx (by linarith : q - 1 - 1 ≤ 0)
    have he' : x ^ (q - 1 - 1) * r ≤ r ^ decay q := by
      rw [decay, min_eq_left (by linarith : q - 1 ≤ 1)]
      apply (mul_le_mul_of_nonneg_right he hr.le).trans_eq
      rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
    exact hs.trans ((show (q - 1) * x ^ (q - 1 - 1) * (y - x) ^ 2 * r =
        (q - 1) * (x ^ (q - 1 - 1) * r) * (y - x) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hc he' (by positivity) (taylorConst_pos hq).le) (sq_nonneg _)))

end Boltzmann.Povzner.RealMoment
