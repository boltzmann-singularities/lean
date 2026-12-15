module

public import BoltzmannBlowup.Mild.Bounds
public import BoltzmannBlowup.Profile.FastLoss

/-!
# Replacing the relative speed by the radial speed

For (2.9), `eq:profile`, the proof of §2.7 replaces |v−w|^γ by |w|^γ.
The estimate `relative_speed_error` applies to every nonzero w by
comparing the ratio of the two speeds with one. Theorem
`GasBall.radial_frequency_error` gives an explicit O(d) error before
normalisation, with no restriction on the observer's position.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set

namespace BoltzmannBlowup

private theorem ratio_power_error (k : Kernel) {a : ℝ} (ha : 0 ≤ a) :
    |a ^ k.γ - 1| ≤ |a - 1| := by
  rcases le_total a 1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one ha h k.nonneg)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [Real.self_le_rpow_of_le_one ha h k.le_one]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow h k.nonneg)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_sub (Real.rpow_le_self_of_one_le h k.le_one) le_rfl

/-- The relative speed error is at most |v| |w|^(γ−1), including
the constant kernel and the diagonal v = w ≠ 0. -/
theorem relative_speed_error (k : Kernel) (v : Vel) {w : Vel} (hw : w ≠ 0) :
    |‖v - w‖ ^ k.γ - ‖w‖ ^ k.γ| ≤ ‖v‖ * ‖w‖ ^ (k.γ - 1) := by
  have hr := norm_pos_iff.mpr hw
  have hp := Real.rpow_pos_of_pos hr k.γ
  have h := ratio_power_error k (div_nonneg (norm_nonneg (v - w)) hr.le)
  rw [Real.div_rpow (norm_nonneg _) hr.le, div_sub_one hp.ne', div_sub_one hr.ne',
    abs_div, abs_div, abs_of_pos hp, abs_of_pos hr] at h
  have he : |‖v - w‖ - ‖w‖| ≤ ‖v‖ := by
    rw [norm_sub_rev]
    simpa only [sub_right_comm w v w, sub_self, zero_sub, norm_neg] using
      abs_norm_sub_norm_le (w - v) w
  have h' := h.trans (div_le_div_of_nonneg_right he hr.le)
  rw [Real.rpow_sub_one hr.ne', ← mul_div_assoc, mul_div_right_comm]
  exact (div_le_iff₀ hp).mp h'

/-- The error majorant is integrable over the whole velocity space by (2.3). -/
theorem speed_error_integral (k : Kernel) :
    Integrable (fun w : Vel => ‖w‖ ^ (k.γ - 1) * profile k w) ∧
      (∫ w : Vel, ‖w‖ ^ (k.γ - 1) * profile k w) ≤ 16 * π := by
  have hu : {w : Vel | 1 ≤ bracket w} = univ :=
    eq_univ_of_forall fun w => Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖w‖))
  simpa only [hu, zero_sub, norm_neg, integrableOn_univ, setIntegral_univ, div_one] using
    loss_tail k 0 zero_lt_one

variable {k : Kernel} {D t : ℝ} {f : Gas}

/-- Removing v from the relative speed costs at most 16πD |v| in the
unnormalised frequency. For the fixed point D = 2d. -/
theorem GasBall.radial_frequency_error (hf : GasBall k D f) (ht : t ≠ 1) (x v : Vel) :
    |loss k f t x v - (∫ w : Vel, ‖w‖ ^ k.γ * f t x w)| ≤ D * ‖v‖ * (16 * π) := by
  obtain ⟨hi, hb⟩ := speed_error_integral k
  have hr : Integrable (fun w : Vel => ‖w‖ ^ k.γ * f t x w) := by
    simpa only [zero_sub, norm_neg] using hf.loss_integrable ht x 0
  have hD := hf.radius_nonneg
  rw [loss, ← integral_sub (hf.loss_integrable ht x v) hr, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (D * ‖v‖)) ?_).trans ?_
  · filter_upwards [volume.ae_ne (0 : Vel)] with w hw
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hf.nonneg _ _ _)]
    have h := (hf.le t x w).trans (mul_le_mul_of_nonneg_left (envelope_le_profile _ _ _ _) hD)
    exact (mul_le_mul (relative_speed_error k v hw) h (hf.nonneg _ _ _) (by positivity)).trans_eq
      (by ring)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end BoltzmannBlowup
