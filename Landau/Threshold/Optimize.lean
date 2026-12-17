module

public import Landau.Threshold.Fourier

/-!
# The interpolation exponent and the critical power

Optimise a sum of a low-frequency and a high-frequency bound as in
Remark `rem:threshold`. Keeping the numerical constants separate lets us
apply the same estimate to a single spatial slice and to the velocity
integral. A positive regularisation of the two norms covers the zero
cases without dividing by either norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real FourierTransform
open scoped Topology ENNReal
namespace Landau.Threshold

/-- The interpolation exponent of the homogeneous Sobolev seminorm. -/
def alpha (σ : ℝ) : ℝ := 6 / (2 * σ + 3)

variable {σ m h A B X : ℝ}

/-- Both interpolation weights are strictly positive. -/
theorem alpha_mem (hσ : 3 / 2 < σ) : alpha σ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd : 0 < 2 * σ + 3 := by linarith
  exact ⟨div_pos (by norm_num) hd, (div_lt_one hd).mpr (by linarith)⟩

/-- Exact reduction of the power in the last line of the remark. -/
theorem power_identity (hσ : 3 / 2 < σ) :
    (-3 + 2 * alpha σ) * 2 / alpha σ = 1 - 2 * σ := by
  have hd : 0 < 2 * σ + 3 := by linarith
  unfold alpha
  field_simp
  ring

/-- The exterior velocity power is strictly integrable in dimension three
exactly beyond the critical exponent two. -/
theorem power_lt_iff (hσ : 3 / 2 < σ) :
    (-3 + 2 * alpha σ) * 2 / alpha σ < -3 ↔ 2 < σ := by
  rw [power_identity hσ]
  constructor <;> intro h <;> linarith

private theorem balance_pos (hσ : 3 / 2 < σ) (hm : 0 < m) (hh : 0 < h)
    (hx : ∀ a : ℝ, 0 < a → X ≤ A * a ^ 3 * m + B * a ^ (3 / 2 - σ) * h) :
    X ≤ (A + B) * m ^ (1 - alpha σ) * h ^ alpha σ := by
  let b := σ + 3 / 2
  have hb : 0 < b := by unfold b; linarith
  have hd : 0 < 2 * σ + 3 := by linarith
  let a := (h / m) ^ b⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hh hm) _
  have hs : a ^ b = h / m := by
    unfold a
    rw [← Real.rpow_mul (div_pos hh hm).le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have he : a ^ (3 / 2 - σ) * h = a ^ 3 * m := by
    calc
      _ = a ^ (3 / 2 - σ) * (a ^ b * m) := by rw [hs, div_mul_cancel₀ _ hm.ne']
      _ = a ^ 3 * m := by
        rw [← mul_assoc, ← Real.rpow_add ha, show 3 / 2 - σ + b = (3 : ℝ) by unfold b; ring,
          Real.rpow_ofNat]
  have hx' : a ^ 3 * m = m ^ (1 - alpha σ) * h ^ alpha σ := by
    have hc : b⁻¹ * ((3 : ℕ) : ℝ) = alpha σ := by
      push_cast
      unfold alpha
      rw [show 2 * σ + 3 = 2 * b by unfold b; ring]
      field_simp
      ring
    unfold a
    rw [← Real.rpow_mul_natCast (div_pos hh hm).le, hc, Real.div_rpow hh.le hm.le,
      Real.rpow_sub hm, Real.rpow_one]
    ring
  refine (hx a ha).trans_eq ?_
  rw [mul_assoc A, mul_assoc B, he, hx']
  ring

/-- Optimisation for both the slice inequality and its velocity-integrated version. -/
theorem balance (hσ : 3 / 2 < σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hx : ∀ a : ℝ, 0 < a → X ≤ A * a ^ 3 * m + B * a ^ (3 / 2 - σ) * h) :
    X ≤ (A + B) * m ^ (1 - alpha σ) * h ^ alpha σ := by
  have hα := alpha_mem hσ
  have hc : Continuous (fun δ : ℝ =>
      (A + B) * (m + δ) ^ (1 - alpha σ) * (h + δ) ^ alpha σ) :=
    (continuous_const.mul ((continuous_const.add continuous_id').rpow_const
      (fun _ => Or.inr (sub_nonneg.mpr hα.2.le)))).mul
        ((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr hα.1.le))
  have ht : Tendsto (fun δ : ℝ => (A + B) * (m + δ) ^ (1 - alpha σ) * (h + δ) ^ alpha σ)
      (𝓝[>] 0) (𝓝 ((A + B) * m ^ (1 - alpha σ) * h ^ alpha σ)) := by
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  refine balance_pos hσ (by positivity) (by positivity) fun a ha => (hx a ha).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) (by positivity))

/-- The optimised pointwise interpolation estimate in `rem:threshold`. -/
theorem interpolation {f : Vel → ℂ} (hσ : 3 / 2 < σ) (hf : Integrable f)
    (hh : Integrable (homSquare σ f)) :
    essSup (fun x => ‖f x‖ₑ) volume ≤ ENNReal.ofReal
      ((lowFactor + highFactor σ) * mass f ^ (1 - alpha σ) * homogeneous σ f ^ alpha σ) := by
  have hi := (split_fourier hσ zero_lt_one hf hh).1
  refine (essSup_le_fourier hf hi).trans (ENNReal.ofReal_le_ofReal ?_)
  exact balance hσ (by unfold lowFactor; positivity) (Real.sqrt_nonneg _)
    (mass_nonneg f) (homogeneous_nonneg σ f) (fun _ ha => (split_fourier hσ ha hf hh).2)

end Landau.Threshold
