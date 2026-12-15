module

public import BoltzmannBlowup.Fluid.Gain.Geometry
public import BoltzmannBlowup.Fluid.Gain.Radial

/-!
# Polynomial convolution estimates

Section 4, the integral in the proof of `eq:plane`. We allow general
orders of the local singularity. The main declaration
`polynomial_convolution` includes both inverse powers used there. For
an integrable velocity weight, comparison with two translated integrable
functions avoids the final split at large velocities.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Real
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

namespace BoltzmannBlowup.Fluid.Gain

private theorem convolution_point {i j D : ℝ} (hi : 0 ≤ i) (v z : Vel) (ha : 0 < ‖z - v‖)
    (h₁ : bracket z ^ (-j) ≤ D)
    (h₂ : ‖z - v‖ ≤ bracket z → ‖z - v‖ ^ (-i) * bracket z ^ (i - j) ≤ D) :
    ‖z - v‖ ^ (-i) * bracket z ^ (-j) ≤ 2 ^ i * bracket v ^ (-i) * D := by
  have hV := bracket_pos v
  have hZ := bracket_pos z
  rcases le_total (bracket z) ‖z - v‖ with hz | hz
  · have hv : bracket v ≤ 2 * ‖z - v‖ := by linarith only [hz, bracket_triangle v z]
    exact mul_le_mul (decay_compare hV ha zero_lt_two hi hv) h₁ (by positivity) (by positivity)
  · have hv : bracket v ≤ 2 * bracket z := by linarith only [hz, bracket_triangle v z]
    calc
      _ = bracket z ^ (-i) * (‖z - v‖ ^ (-i) * bracket z ^ (i - j)) := by
        rw [mul_left_comm, ← Real.rpow_add hZ, show -i + (i - j) = -j by ring]
      _ ≤ _ := mul_le_mul (decay_compare hV hZ zero_lt_two hi hv) (h₂ hz)
        (by positivity) (by positivity)

private theorem shifted_power_le {i j : ℝ} (hij : i ≤ j) (v z : Vel)
    (ha : 0 < ‖z - v‖) (hz : ‖z - v‖ ≤ bracket z) :
    ‖z - v‖ ^ (-i) * bracket z ^ (i - j) ≤ ‖z - v‖ ^ (-j) := by
  calc
    _ ≤ ‖z - v‖ ^ (-i) * ‖z - v‖ ^ (i - j) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hz (sub_nonpos.mpr hij)) (by positivity)
    _ = _ := by rw [← Real.rpow_add ha, show -i + (i - j) = -j by ring]

/-- For an integrable polynomial input the convolution has the full decay
of the singular kernel. -/
theorem convolution_integrable {i j : ℝ} (hi : 0 ≤ i) (hi' : i < 3) (hj : 3 < j) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vel, IntegralBound volume
      (fun z : Vel => ‖z - v‖ ^ (-i) * bracket z ^ (-j)) (C * bracket v ^ (-i)) := by
  obtain ⟨D, hD, hd⟩ := polynomial_mass hj
  have hi₀ := sub_pos.mpr hi'
  have hj₀ := sub_pos.mpr hj
  let L := 4 * π / (3 - i) + 4 * π / (j - 3)
  refine ⟨2 ^ i * (D + L), by unfold L; positivity, fun v => ?_⟩
  have h := (inner_power_bound hi' zero_lt_one).add
    (outer_power_bound hj zero_lt_one) (measurable_inner_power i 1)
  simp only [Real.one_rpow, mul_one] at h
  have hm : Measurable (fun z : Vel => innerPower i 1 z + outerPower j 1 z) :=
    (measurable_inner_power _ _).add (measurable_outer_power _ _)
  have h' := hd.add (h.comp (measurePreserving_sub_right volume v) hm)
    (by unfold bracket; fun_prop)
  have hV := bracket_pos v
  rw [mul_right_comm]
  refine IntegralBound.mono_ae (h'.const_mul (show 0 ≤ 2 ^ i * bracket v ^ (-i) by positivity)) ?_
  filter_upwards [volume.ae_ne v] with z hz
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hZ := bracket_pos z
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖z - v‖ ^ (-i) * bracket z ^ (-j))]
  refine le_trans ?_ (le_abs_self _)
  refine convolution_point hi v z ha (le_add_of_nonneg_right
    (add_nonneg (inner_power_nonneg _ _ _) (outer_power_nonneg _ _ _))) fun haz => ?_
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rcases le_or_gt ‖z - v‖ 1 with h₁ | h₁
  · refine le_add_of_le_of_nonneg ?_ (outer_power_nonneg _ _ _)
    rw [innerPower, ite_eq_left h₁]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (bracket_one z) (show i - j ≤ 0 by linarith))
  · refine le_add_of_nonneg_of_le (inner_power_nonneg _ _ _) ?_
    rw [outerPower, ite_eq_left h₁]
    exact shifted_power_le (by linarith) v z ha haz

private theorem convolution_interior {i j : ℝ} (hi : 0 ≤ i) (hij : i ≤ j) (v z : Vel)
    (ha : 0 < ‖z - v‖) (hz : 0 < ‖z‖) (h : ‖z‖ ≤ 2 * bracket v) :
    ‖z - v‖ ^ (-i) * bracket z ^ (-j) ≤ 2 ^ i * bracket v ^ (-i) *
      (innerPower j (3 * bracket v) z + innerPower j (3 * bracket v) (z - v)) := by
  have hv := bracket_pos v
  refine convolution_point hi v z ha ?_ fun haz => ?_
  · refine le_add_of_le_of_nonneg ?_ (inner_power_nonneg _ _ _)
    rw [innerPower, ite_eq_left (show ‖z‖ ≤ 3 * bracket v by linarith)]
    exact Real.rpow_le_rpow_of_nonpos hz (norm_le_bracket z) (neg_nonpos.mpr (hi.trans hij))
  · refine le_add_of_nonneg_of_le (inner_power_nonneg _ _ _) ?_
    have ht : ‖z - v‖ ≤ 3 * bracket v := by
      linarith only [h, norm_sub_le z v, norm_le_bracket v]
    rw [innerPower, ite_eq_left ht]
    exact shifted_power_le hij v z ha haz

private theorem convolution_exterior {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (v z : Vel)
    (ha : 0 < ‖z - v‖) (hz : 0 < ‖z‖) (h : 2 * bracket v < ‖z‖) :
    ‖z - v‖ ^ (-i) * bracket z ^ (-j) ≤ 2 ^ i * outerPower (i + j) (bracket v) z := by
  have ht : ‖z‖ ≤ 2 * ‖z - v‖ := by
    linarith only [h, norm_le_norm_sub_add z v, norm_le_bracket v]
  rw [outerPower, ite_eq_left (show bracket v < ‖z‖ by linarith)]
  calc
    _ ≤ 2 ^ i * ‖z‖ ^ (-i) * ‖z‖ ^ (-j) := mul_le_mul
      (decay_compare hz ha zero_lt_two hi ht)
      (Real.rpow_le_rpow_of_nonpos hz (norm_le_bracket z) (neg_nonpos.mpr hj))
      (Real.rpow_nonneg (bracket_pos _).le _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hz, neg_add]

/-- Below the mass threshold, the convolution loses exactly the power
three minus the order of the weight. -/
theorem convolution_subcritical {i j : ℝ} (hi : 0 ≤ i) (hij : i ≤ j) (hj : j < 3)
    (ht : 3 < i + j) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vel, IntegralBound volume
      (fun z : Vel => ‖z - v‖ ^ (-i) * bracket z ^ (-j))
      (C * bracket v ^ (-i + (3 - j))) := by
  have hj₀ := sub_pos.mpr hj
  have ht₀ := sub_pos.mpr ht
  let D := 4 * π / (3 - j)
  let E := 4 * π / (i + j - 3)
  refine ⟨2 ^ i * (2 * D * 3 ^ (3 - j) + E), by unfold D E; positivity, fun v => ?_⟩
  have hV := bracket_pos v
  have h := inner_power_bound hj (show 0 < 3 * bracket v by positivity)
  have hm := measurable_inner_power j (3 * bracket v)
  have h' := (h.add (h.comp (measurePreserving_sub_right volume v) hm) hm).const_mul
    (show 0 ≤ 2 ^ i * bracket v ^ (-i) by positivity)
  have h'' := (outer_power_bound ht hV).const_mul (show 0 ≤ 2 ^ i by positivity)
  have hsum := h'.add h'' (measurable_const.mul (hm.add (hm.comp (by fun_prop))))
  refine IntegralBound.enlarge (IntegralBound.mono_ae hsum ?_) (le_of_eq ?_)
  · filter_upwards [volume.ae_ne v, volume.ae_ne (0 : Vel)] with z ha hz
    have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    have h₂ := norm_pos_iff.mpr hz
    have hZ := bracket_pos z
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖z - v‖ ^ (-i) * bracket z ^ (-j))]
    refine le_trans ?_ (le_abs_self _)
    rcases le_or_gt ‖z‖ (2 * bracket v) with hu | hu
    · exact le_add_of_le_of_nonneg (convolution_interior hi hij v z h₁ h₂ hu)
        (mul_nonneg (by positivity) (outer_power_nonneg _ _ _))
    · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity)
        (add_nonneg (inner_power_nonneg _ _ _) (inner_power_nonneg _ _ _)))
        (convolution_exterior hi (hi.trans hij) v z h₁ h₂ hu)
  · unfold D E
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hV.le,
      show 3 - (i + j) = -i + (3 - j) by ring, Real.rpow_add hV]
    ring

/-- Polynomial convolution in the two regimes of the integral estimate
preceding (4.3). Both orders of the singularity are covered. -/
theorem polynomial_convolution {i j : ℝ} (hi : 0 ≤ i) (hi' : i < 3) (hij : i ≤ j)
    (hj : j ≠ 3) (ht : 3 < i + j) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vel, IntegralBound volume
      (fun z : Vel => ‖z - v‖ ^ (-i) * bracket z ^ (-j))
      (C * bracket v ^ (-i + max (3 - j) 0)) := by
  rcases lt_or_gt_of_ne hj with h | h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact convolution_subcritical hi hij h ht
  · rw [max_eq_right (sub_nonpos.mpr h.le), add_zero]
    exact convolution_integrable hi hi' h

end BoltzmannBlowup.Fluid.Gain
