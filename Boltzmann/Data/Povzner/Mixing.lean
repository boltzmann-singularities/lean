module

public import Boltzmann.Data.Povzner.Algebra

/-!
# An algebraic form of the angular sign

In `eq:mom` (5.1), the incoming squared brackets h and k are mixed by the fraction
a = sin²(θ/2). The term linear in the azimuthal perturbation integrates to zero.
The remaining upper bound in `mixed_increment_le` is nonpositive for h ≥ gapConst
n · k, uniformly at *every* angle. This proves the sign for even moments without
taking a limit of ratios.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner

/-- Deterministic mixing of two squared brackets. -/
def mix (a h k : ℝ) : ℝ := (1 - a) * h + a * k

/-- The mean linear coefficient of the azimuthal perturbation. -/
def linearCoeff (n : ℕ) (a h k : ℝ) : ℝ :=
  (n + 2 : ℝ) * (mix a h k ^ (n + 1) - mix a k h ^ (n + 1))

/-- Mixing preserves the sum. -/
theorem mix_sum (a h k : ℝ) : mix a h k + mix a k h = h + k := by
  unfold mix
  ring

/-- Both averages are between the two inputs. -/
theorem mix_bounds {a h k : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hkh : k ≤ h) :
    k ≤ mix a h k ∧ mix a h k ≤ h ∧ k ≤ mix a k h ∧ mix a k h ≤ h := by
  unfold mix
  have h₁ := mul_le_mul_of_nonneg_left hkh ha
  have h₂ := mul_le_mul_of_nonneg_left hkh (sub_nonneg.mpr ha')
  constructor
  · linarith only [h₂]
  exact ⟨by linarith only [h₁], by linarith only [h₁], by linarith only [h₂]⟩

private theorem power_loss_le (n : ℕ) {x h : ℝ} (hx : 0 ≤ x) (hx' : x ≤ h) :
    h ^ (n + 1) - x ^ (n + 1) ≤ (n + 1 : ℝ) * (h - x) * h ^ n := by
  have hh := hx.trans hx'
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' (n + 1))
      (sub_nonneg.mpr hx')
    have hmul := mul_le_mul_of_nonneg_left ih hh
    rw [pow_succ h (n + 1), pow_succ x (n + 1), Nat.cast_succ]
    simp only [pow_succ] at hmul hpow ⊢
    linarith only [hmul, hpow]

/-- Lower estimate on the pair increment, up to its mean-free linear term. -/
theorem mixed_increment_ge (n : ℕ) {a h k z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hk : 0 ≤ k) (hkh : k ≤ h) (hxz : 0 ≤ mix a h k + z) (hyz : 0 ≤ mix a k h - z) :
    -((n + 2 : ℝ) * a * h ^ (n + 2)) + linearCoeff n a h k * z ≤
      (mix a h k + z) ^ (n + 2) + (mix a k h - z) ^ (n + 2) -
        (h ^ (n + 2) + k ^ (n + 2)) := by
  obtain ⟨hx, hxh, hy, hyh⟩ := mix_bounds ha ha' hkh
  have hh := hk.trans hkh
  have hs := mix_sum a h k
  have h₁ := (remainder_bounds n (hk.trans hx) hxh hxz (by linarith only [hs, hyz, hkh])).1
  rw [sub_eq_add_neg (mix a k h) z] at hyz ⊢
  have h₂ := (remainder_bounds n (hk.trans hy) hyh hyz (by linarith only [hs, hxz, hkh])).1
  have hl := power_loss_le (n + 1) (hk.trans hx) hxh
  have hm : h - mix a h k ≤ a * h := by
    unfold mix
    linarith only [mul_nonneg ha hk]
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (n + 2 : ℝ) by positivity)) (pow_nonneg hh (n + 1))
  have hv := pow_le_pow_left₀ hk hy (n + 2)
  unfold remainder at h₁ h₂
  unfold linearCoeff
  push_cast at hl
  rw [pow_succ h (n + 1)] at hl ⊢
  linarith only [h₁, h₂, hl, hu, hv]

/-- Refined upper estimate. The coefficient of the highest moment
is strictly negative for h > gapConst n · k and 0 < a < 1. -/
theorem mixed_increment_le (n : ℕ) {a h k z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hk : 0 ≤ k) (hkh : k ≤ h) (hxz : 0 ≤ mix a h k + z) (hyz : 0 ≤ mix a k h - z)
    (hz : z ^ 2 ≤ 16 * a * (1 - a) * h * k) :
    (mix a h k + z) ^ (n + 2) + (mix a k h - z) ^ (n + 2) -
        (h ^ (n + 2) + k ^ (n + 2)) ≤
      a * (1 - a) * h ^ (n + 1) * (gapConst n * k - h) + linearCoeff n a h k * z := by
  obtain ⟨hx, hxh, hy, hyh⟩ := mix_bounds ha ha' hkh
  have hh := hk.trans hkh
  have hs := mix_sum a h k
  have h₁ := (remainder_bounds n (hk.trans hx) hxh hxz (by linarith only [hs, hyz, hkh])).2
  rw [sub_eq_add_neg (mix a k h) z] at hyz ⊢
  have h₂ := (remainder_bounds n (hk.trans hy) hyh hyz (by linarith only [hs, hxz, hkh])).2
  have hdef := power_deficit n hk hx hy hs
  rw [show (h - mix a h k) * (h - mix a k h) = a * (1 - a) * (h - k) ^ 2 by
    unfold mix; ring] at hdef
  have hr := remainderConst_pos n
  have h₃ := mul_le_mul_of_nonneg_left hz (show 0 ≤ remainderConst n * h ^ n by positivity)
  have hd := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
    (mul_nonneg (pow_nonneg hh n) (sq_nonneg k))
  unfold remainder at h₁ h₂
  unfold linearCoeff gapConst
  rw [pow_succ h n]
  linarith only [h₁, h₂, hdef, h₃, hd]

end Boltzmann.Povzner
