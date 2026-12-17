module

public import Boltzmann.Data.Povzner.Frequency

/-!
# Integrable time coefficient in the moment bound

The argument for `eq:mom` (5.1) combines the partner estimate with uV ≤ H + X.
With b = 2n+4 we split at H = u^(−1/b), giving a common integrable coefficient 1 +
u^(−1+2/b) on the bth spatial moment and the first velocity moment.

The relevant bounds are `integrable_momentRate`, `spatial_factor` and
`velocity_factor`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Set

/-- Exponent of the integrable time singularity for the bth moment. -/
def timeExponent (n : ℕ) : ℝ := 1 - 2 * ((↑(2 * n + 4 : ℕ) : ℝ))⁻¹

/-- The exponent lies in the integrable range. -/
theorem timeExponent_mem (n : ℕ) : timeExponent n ∈ Ico (0 : ℝ) 1 := by
  have hn : 0 < (↑(2 * n + 4 : ℕ) : ℝ) := by positivity
  unfold timeExponent
  constructor
  · rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hn]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact sub_lt_self _ (by positivity)

/-- A common Gronwall coefficient for both types of moments. -/
def momentRate (n : ℕ) (t : ℝ) : ℝ := 1 + |1 - t| ^ (-timeExponent n)

/-- This coefficient is bounded below by one. -/
theorem one_le_momentRate (n : ℕ) (t : ℝ) : 1 ≤ momentRate n t :=
  le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

/-- The coefficient is measurable. -/
theorem measurable_momentRate (n : ℕ) : Measurable (momentRate n) := by
  unfold momentRate
  fun_prop

/-- The time coefficient is integrable on the full slab. -/
theorem integrable_momentRate (n : ℕ) :
    IntervalIntegrable (momentRate n) volume 0 2 := by
  obtain ⟨h0, h1⟩ := timeExponent_mem n
  have hE := (E_line_integrable h0 h1 0 0).const_mul 4
  refine (intervalIntegrable_const (c := (1 : ℝ))).add
    (hE.mono_fun' (f := fun t => |1 - t| ^ (-timeExponent n)) (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : |1 - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  rw [Real.norm_of_nonneg (by positivity)]
  exact time_le_E h1 ht' _ _

private theorem ratio_le {U V X u : ℝ} (hU : 1 ≤ U) (hX : 1 ≤ X)
    (huV : u * V ≤ U + X) :
    u * (V / X ^ 3) ≤ 2 * U := by
  have hx := zero_lt_one.trans_le hX
  have h₁ : 1 ≤ X ^ 3 := one_le_pow₀ hX
  have h₂ : X ≤ X ^ 3 := le_self_pow₀ hX (by decide)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h₃ := le_mul_of_one_le_right (zero_le_one.trans hU) h₁
  have h₄ := h₂.trans (le_mul_of_one_le_left (zero_le_one.trans h₁) hU)
  linarith only [huV, h₃, h₄]

private theorem small_forcing {u q U X : ℝ} (n : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hqu : q ^ (2 * n + 4) = u) (hU : 1 ≤ U) (hX : 1 ≤ X) (h : q * U ≤ 1) :
    u * U ^ (2 * n + 1) ≤ q ^ 2 * X ^ 3 := by
  have hU' := zero_le_one.trans hU
  have h₁ : q * (q * U) ^ (2 * n + 1) ≤ 1 :=
    (mul_le_of_le_one_right hq (pow_le_one₀ (by positivity) h)).trans hq'
  rw [← hqu]
  calc
    _ = q ^ 2 * (q * (q * U) ^ (2 * n + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans (one_le_pow₀ hX)) (sq_nonneg _)

private theorem forcing {u U V X : ℝ} (n : ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hX : 1 ≤ X) (huV : u * V ≤ U + X) :
    U ^ (2 * n + 1) * (V / X ^ 3) ≤
      u ^ (-timeExponent n) * (2 * U ^ (2 * n + 4) + V) := by
  let q : ℝ := u ^ ((↑(2 * n + 4 : ℕ) : ℝ))⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := Real.rpow_le_one hu.le hu' (by positivity)
  have hqu : q ^ (2 * n + 4) = u := Real.rpow_inv_natCast_pow hu.le (by omega)
  have hx := zero_lt_one.trans_le hX
  have hU' := zero_le_one.trans hU
  have hs : u * u ^ (-timeExponent n) = q ^ 2 := by
    unfold q timeExponent
    rw [← Real.rpow_mul_natCast hu.le, show
      ((↑(2 * n + 4 : ℕ) : ℝ))⁻¹ * ↑(2 : ℕ) =
        1 + -(1 - 2 * ((↑(2 * n + 4 : ℕ) : ℝ))⁻¹) by push_cast; ring,
      Real.rpow_add hu, Real.rpow_one]
  apply le_of_mul_le_mul_left _ hu
  rw [← mul_assoc u (u ^ _), hs]
  rcases le_total (q * U) 1 with h | h
  · have hb := small_forcing n hq hq' hqu hU hX h
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (sq_nonneg q))
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb hV]
  have ht := mul_le_mul_of_nonneg_left (ratio_le hU hX huV)
    (pow_nonneg hU' (2 * n + 1))
  have hb := le_mul_of_one_le_right (show 0 ≤ 2 * U ^ (2 * n + 2) by positivity)
    (one_le_pow₀ h (n := 2))
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) (sq_nonneg q))
  exact (le_of_eq (mul_left_comm _ _ _)).trans (ht.trans
    ((le_of_eq (by ring)).trans (hb.trans_eq (by ring))))

/-- The loss frequency weighted by H^(b−3) can be integrated against
the bth H moment and the first velocity moment. -/
theorem spatial_factor (n : ℕ) {t : ℝ} (ht : |1 - t| ≤ 1) (ht' : t ≠ 1) (x v : Vel) :
    H t x v ^ (2 * n + 4 - 3) * (1 + bracket v / bracket x ^ 3) ≤
      2 * momentRate n t * (H t x v ^ (2 * n + 4) + bracket v) := by
  have hu : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr ht'.symm)
  have hH : 1 ≤ H t x v := one_le_bracket _
  have hv := bracket_pos v
  have h := forcing n hu ht hH hv.le (one_le_bracket x) (u_mul_V_le ht x v)
  have hh := pow_le_pow_right₀ hH (show 2 * n + 1 ≤ 2 * n + 4 by omega)
  have hH' := zero_le_one.trans hH
  unfold momentRate
  rw [show 2 * n + 4 - 3 = 2 * n + 1 by omega]
  linarith only [h, hh, pow_nonneg hH' (2 * n + 4), hv,
    mul_nonneg (Real.rpow_nonneg hu.le (-timeExponent n)) hv.le]

/-- In velocity the linear factor is absorbed by the one spare power. -/
theorem velocity_factor (n : ℕ) (t : ℝ) (x v : Vel) :
    bracket v ^ (2 * n + 4 - 1) * (1 + bracket v / bracket x ^ 3) ≤
      2 * momentRate n t * (bracket v ^ (2 * n + 4) + bracket v) := by
  have hv := bracket_pos v
  have h₁ := div_le_self hv.le (one_le_pow₀ (one_le_bracket x) (n := 3))
  have h₂ := add_le_add (one_le_bracket v) h₁
  apply (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hv.le _)).trans
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left (one_le_momentRate n t)
    (by norm_num : (0 : ℝ) ≤ 2)) (le_add_of_nonneg_right hv.le) (pow_nonneg hv.le _)
    (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_momentRate n t))))
  rw [show 2 * n + 4 - 1 = 2 * n + 3 by omega]
  exact le_of_eq (by ring)

end Boltzmann.Povzner
