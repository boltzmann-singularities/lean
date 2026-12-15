module

public import BoltzmannBlowup.Fluid.Gain.Mass
public import BoltzmannBlowup.Fluid.Gain.Polynomial

/-!
# A narrow slower partner

Section 4, after `eq:plane` (4.3). We use the first mass estimate twice.
On the side where the bracket of the slower velocity controls the output,
one power of decay is shifted onto the singular kernel up to the splitting
scale. Beyond this scale we can use the mass with one less power. The
main declarations are `loose_convolution` and `ordered_polynomial_envelope`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace BoltzmannBlowup.Fluid.Gain

/-- The seven-power profile is dominated by its polynomial weight. -/
theorem loose_le (ε T j t : ℝ) (x z : Vel) : loose ε T j t x z ≤ bracket z ^ (-j) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos _).le _)
    (decay_le_one (by norm_num : (0 : ℝ) ≤ 7) _)

/-- The algebraic time loss at the splitting velocity is bounded by k. -/
theorem scale_le_timeWeight {T t j : ℝ} (hne : t ≠ T) (hj : decayQ ≤ j) :
    velocityScale T t ^ (3 - j) ≤ timeWeight T t := by
  rw [velocityScale_pow hne]
  refine Real.rpow_le_rpow_of_exponent_ge (timeScale_pos hne) (min_le_left _ _) ?_
  rw [le_div_iff₀ (by norm_num [transportB] : 0 < 1 + transportB)]
  unfold transportB
  unfold decayQ at hj
  linarith

private theorem slow_small {ε T t j R : ℝ} (hj : 1 ≤ j) (hR : 0 < R)
    (x v z : Vel) (ha : 0 < ‖z - v‖) (hz : ‖z - v‖ ≤ bracket z) :
    ‖z - v‖ ^ (-(1 : ℝ)) * loose ε T (j - 1) t x z ≤
      innerPower j R (z - v) + R⁻¹ * loose ε T (j - 1) t x z := by
  rcases le_total ‖z - v‖ R with h | h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (loose_pos _ _ _ _ _ _).le)
    rw [innerPower, ite_eq_left h]
    calc
      _ ≤ ‖z - v‖ ^ (-(1 : ℝ)) * ‖z - v‖ ^ (-(j - 1)) :=
        mul_le_mul_of_nonneg_left ((loose_le _ _ _ _ _ _).trans
          (Real.rpow_le_rpow_of_nonpos ha hz (by linarith))) (by positivity)
      _ = _ := by rw [← Real.rpow_add ha, show -1 + -(j - 1) = -j by ring]
  · refine le_add_of_nonneg_of_le (inner_power_nonneg _ _ _) ?_
    rw [Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hR h) (loose_pos _ _ _ _ _ _).le

private theorem slow_point {ε T t j R : ℝ} (hj : 1 ≤ j) (hR : 0 < R)
    (x v z : Vel) (ha : 0 < ‖z - v‖) :
    ‖z - v‖ ^ (-(1 : ℝ)) * loose ε T j t x z ≤
      2 * bracket v ^ (-(1 : ℝ)) * (loose ε T j t x z +
        (innerPower j R (z - v) + R⁻¹ * loose ε T (j - 1) t x z)) := by
  have hv := bracket_pos v
  have hi : 0 ≤ innerPower j R (z - v) + R⁻¹ * loose ε T (j - 1) t x z :=
    add_nonneg (inner_power_nonneg _ _ _) (mul_nonneg (by positivity) (loose_pos _ _ _ _ _ _).le)
  rcases le_total (bracket z) ‖z - v‖ with hz | hz
  · have hu := decay_compare hv ha zero_lt_two zero_le_one
      (by linarith only [hz, bracket_triangle v z])
    rw [Real.rpow_one] at hu
    exact mul_le_mul hu (le_add_of_nonneg_right hi) (loose_pos _ _ _ _ _ _).le (by positivity)
  · have hu := decay_compare hv (bracket_pos z) zero_lt_two zero_le_one
      (by linarith only [hz, bracket_triangle v z])
    rw [Real.rpow_one] at hu
    calc
      _ = bracket z ^ (-(1 : ℝ)) * (‖z - v‖ ^ (-(1 : ℝ)) * loose ε T (j - 1) t x z) := by
        rw [mul_left_comm, loose, loose, ← mul_assoc (bracket z ^ (-(1 : ℝ))),
          ← Real.rpow_add (bracket_pos z), show -1 + -(j - 1) = -j by ring]
      _ ≤ _ := mul_le_mul hu (le_add_of_nonneg_of_le (loose_pos _ _ _ _ _ _).le
        (slow_small hj hR x v z ha hz)) (mul_nonneg (by positivity) (loose_pos _ _ _ _ _ _).le)
        (by positivity)

/-- Singular convolution estimate immediately following (4.3), with the
exact time loss from (4.2). -/
theorem loose_convolution {ε T j : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hj₀ : 1 + transportB ≤ j) (hj : j < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      IntegralBound volume (fun z => ‖z - v‖ ^ (-(1 : ℝ)) * loose ε T j t x z)
        (C * bracket v ^ (-(1 : ℝ)) * velocityScale T t ^ (3 - j)) := by
  obtain ⟨C, hC, hc⟩ := loose_mass hε hT (show transportB ≤ j by linarith) hj
  obtain ⟨D, hD, hd⟩ := loose_mass hε hT (show transportB ≤ j - 1 by linarith) (by linarith)
  have hj' := sub_pos.mpr hj
  refine ⟨2 * (C + (4 * π / (3 - j) + D)), by positivity,
    fun t ht hne x v => ?_⟩
  have hR := zero_lt_one.trans_le (velocityScale_one hne)
  have hv := bracket_pos v
  have hx := decay_le_one transportB_pos.le x
  have h₁ := (hc t ht hne x).enlarge
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hx) (Real.rpow_nonneg hR.le _))
  have h₂ := (hd t ht hne x).enlarge
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD.le hx) (Real.rpow_nonneg hR.le _))
  have h₃ := (inner_power_bound hj hR).comp (measurePreserving_sub_right volume v)
    (measurable_inner_power j _)
  have h₄ := h₃.add (h₂.const_mul (inv_nonneg.mpr hR.le))
    ((measurable_inner_power j _).comp (by fun_prop))
  have h := (h₁.add h₄ (measurable_loose _ _ _ _ _)).const_mul
    (show 0 ≤ 2 * bracket v ^ (-(1 : ℝ)) by positivity)
  refine (h.mono_ae ?_).enlarge (le_of_eq ?_)
  · filter_upwards [volume.ae_ne v] with z hz
    have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [abs_of_nonneg (mul_nonneg (by positivity) (loose_pos _ _ _ _ _ _).le)]
    exact (slow_point (by linarith [transportB_pos]) hR x v z ha).trans (le_abs_self _)
  · rw [show 3 - (j - 1) = (3 - j) + 1 by ring, Real.rpow_add hR, Real.rpow_one]
    field_simp

/-- A faster polynomial input paired with the seven-power profile. -/
theorem ordered_polynomial_loose {ε T m j : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hm : 1 < m) (hj₀ : decayQ ≤ j) (hj : j < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      OrderedBound (fun u => bracket u ^ (-m)) (loose ε T j t x) v
        (C * timeWeight T t * bracket v ^ (-m)) := by
  have hq : 1 + transportB ≤ decayQ := by norm_num [transportB, decayQ]
  obtain ⟨D, hD, hd⟩ := loose_convolution hε hT (hq.trans hj₀) hj
  have hm' := sub_pos.mpr hm
  refine ⟨4 ^ m * (2 / (m - 1) * D), by positivity, fun t ht hne x v => ?_⟩
  have hv := bracket_pos v
  have he := (hd t ht hne x v).enlarge
    (mul_le_mul_of_nonneg_left (scale_le_timeWeight hne hj₀) (by positivity))
  refine (ordered_polynomial_of_convolution hm (measurable_loose _ _ _ _ _) he).enlarge
    (le_of_eq ?_)
  rw [show 1 - m = -m + 1 by ring, Real.rpow_add hv, Real.rpow_one, Real.rpow_neg_one]
  field_simp

/-- The propagation estimate on a polynomial weight placed on the
faster input, for the envelope on the slower one. -/
theorem ordered_polynomial_envelope {ε T m : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hm : 1 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      OrderedBound (fun u => bracket u ^ (-m)) (envelope ε T t x) v
        (C * timeWeight T t * bracket v ^ (-m)) := by
  obtain ⟨D, hD, hd⟩ := ordered_polynomial_loose hε hT hm
    (show decayQ ≤ decayP by norm_num [decayQ, decayP]) (by norm_num [decayP])
  obtain ⟨E, hE, he⟩ := ordered_polynomial hm (show (3 : ℝ) < 9 / 2 by norm_num)
  refine ⟨D + E, by positivity, fun t ht hne x v => ?_⟩
  have hv := bracket_pos v
  have h := (hd t ht hne x v).add_right (he v) (by unfold bracket; fun_prop)
    (measurable_loose _ _ _ _ _)
  refine (h.mono ?_).enlarge ?_
  · intro p _
    rw [QplusTerm, QplusTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _),
      abs_of_pos (envelope_pos _ _ _ _ _), envelope, neg_div]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (narrow_le_loose _ _ _ _ _ _) _)
      (Real.rpow_nonneg (bracket_pos _).le _)
  · rw [add_mul, add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hE.le (timeWeight_one hne)) (by positivity)) _

end BoltzmannBlowup.Fluid.Gain
