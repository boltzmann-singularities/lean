module

public import BoltzmannBlowup.Fluid.Gain.Localisation
public import BoltzmannBlowup.Fluid.Gain.Slow

/-!
# A faster narrow input

Section 4, `eq:plane` (4.3). Combining the radial integral with the
localised plane estimate gives the full minimum in `ordered_plane`.
The theorem `ordered_plane_weight` exchanges any order between zero and
two of time decay for velocity decay. The general spatial factor can
be extracted before applying these estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open BoltzmannBlowup.Regular (bracket_one)

namespace BoltzmannBlowup.Fluid.Gain

private theorem plane_first {m j : ℝ} (hm : 1 < m) (hj : 2 < j) (hne : j ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε T t : ℝ) (x v : Vel),
      OrderedBound (loose ε T m t x) (fun z => bracket z ^ (-j)) v
        (C * bracket v ^ (-m + max (3 - j) 0)) := by
  obtain ⟨D, hD, hd⟩ := polynomial_convolution zero_le_one (by norm_num)
    (by linarith : 1 ≤ j) hne (by linarith)
  have hm' := sub_pos.mpr hm
  refine ⟨4 ^ m * (2 / (m - 1) * D), by positivity, fun ε T t x v => ?_⟩
  have h := ordered_polynomial_of_convolution hm (by unfold bracket; fun_prop) (hd v)
  refine (h.mono ?_).enlarge (le_of_eq ?_)
  · intro p _
    rw [QplusTerm, QplusTerm, abs_mul, abs_of_pos (loose_pos _ _ _ _ _ _),
      abs_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)]
    exact mul_le_mul_of_nonneg_right (loose_le _ _ _ _ _ _)
      (Real.rpow_nonneg (bracket_pos _).le _)
  · have hv := bracket_pos v
    rw [show 1 - m = -m + 1 by ring, Real.rpow_add hv, Real.rpow_one,
      Real.rpow_add hv, Real.rpow_neg_one, Real.rpow_add hv]
    field_simp

private theorem plane_second_factor {V : ℝ} (hV : 0 < V) (m E D C r : ℝ) :
    2 ^ m * V ^ (-m) * (D * |(V / 2) ^ transportB * r|⁻¹ ^ 2 * (C * V ^ (-2 + E))) =
      (2 ^ m * D * (2 ^ transportB) ^ 2 * C) * V ^ (-m + E) *
        (|r| * V ^ (1 + transportB))⁻¹ ^ 2 := by
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < V / 2) _),
    Real.div_rpow hV.le zero_le_two, Real.rpow_add hV, Real.rpow_neg hV.le 2,
    Real.rpow_ofNat, Real.rpow_add hV, Real.rpow_add hV, Real.rpow_one,
    mul_inv_rev, inv_div, mul_inv_rev]
  ring

private theorem plane_second {m j : ℝ} (hm : 1 < m) (hj : 2 < j) (hne : j ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε T t : ℝ}, 0 < ε → t ≠ T → ∀ x v,
      OrderedBound (loose ε T m t x) (fun z => bracket z ^ (-j)) v
        (C * bracket v ^ (-m + max (3 - j) 0) *
          (|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2) := by
  obtain ⟨D, hD, hd⟩ := ordered_localised
  obtain ⟨C, hC, hc⟩ := polynomial_convolution zero_le_two (by norm_num)
    hj.le hne (by linarith)
  refine ⟨2 ^ m * D * (2 ^ transportB) ^ 2 * C, by positivity, ?_⟩
  intro ε T t hε ht x v
  exact (hd ε T t m hε ht (by linarith) _ (by unfold bracket; fun_prop) x v _ (hc v)).enlarge
    (plane_second_factor (bracket_pos v) m _ D C _).le

/-- Both alternatives in the estimate (4.3), with the first velocity
ordered to be faster and the slower input polynomial. -/
theorem ordered_plane {m j : ℝ} (hm : 1 < m) (hj : 2 < j) (hne : j ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε T t : ℝ}, 0 < ε → t ≠ T → ∀ x v,
      OrderedBound (loose ε T m t x) (fun z => bracket z ^ (-j)) v
        (C * bracket v ^ (-m + max (3 - j) 0) *
          min 1 ((|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2)) := by
  obtain ⟨C, hC, hc⟩ := plane_first hm hj hne
  obtain ⟨D, hD, hd⟩ := plane_second hm hj hne
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  intro ε T t hε ht x v
  have hv := bracket_pos v
  rcases le_total 1 ((|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2) with h | h
  · rw [min_eq_left h, mul_one]
    exact (hc ε T t x v).enlarge (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [min_eq_right h]
    exact (hd hε ht x v).enlarge (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

private theorem min_inv_pow {u α : ℝ} (hu : 0 < u) (hα : 0 ≤ α) (hα' : α ≤ 2) :
    min 1 (u⁻¹ ^ 2) ≤ u ^ (-α) := by
  rcases le_total u 1 with h | h
  · exact (min_le_left _ _).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h (neg_nonpos.mpr hα))
  · refine (min_le_right _ _).trans ?_
    rw [inv_pow, ← Real.rpow_ofNat, ← Real.rpow_neg hu.le]
    exact Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hα')

private theorem plane_trade {ε T t α : ℝ} (hε : 0 < ε) (ht : t ≠ T)
    (hα : 0 ≤ α) (hα' : α ≤ 2) (v : Vel) :
    min 1 ((|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2) ≤
      ε ^ α * timeScale T t ^ (-α) * bracket v ^ (-(α * (1 + transportB))) := by
  have hv := bracket_pos v
  have hs := timeScale_pos ht
  have hr := (div_pos hs hε).trans_le (flight_lower hε T t)
  refine (min_inv_pow (by positivity) hα hα').trans ?_
  have h := mul_le_mul_of_nonneg_right (flight_lower hε T t)
    (Real.rpow_nonneg hv.le (1 + transportB))
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hα)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hs.le hε.le,
    Real.rpow_neg hε.le, div_inv_eq_mul, ← Real.rpow_mul hv.le,
    show (1 + transportB) * -α = -(α * (1 + transportB)) by ring, mul_comm _ (ε ^ α)]

/-- Quantitative trade between time and velocity in (4.3). This form
includes the bounded-time version by taking the trade exponent equal to two. -/
theorem ordered_plane_weight {ε m j α d : ℝ} (hε : 0 < ε)
    (hm : 1 < m) (hj : 2 < j) (hne : j ≠ 3) (hα : 0 ≤ α) (hα' : α ≤ 2)
    (hd : d ≤ m - max (3 - j) 0 + α * (1 + transportB)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T t : ℝ}, t ≠ T → ∀ x v,
      OrderedBound (loose ε T m t x) (fun z => bracket z ^ (-j)) v
        (C * timeScale T t ^ (-α) * bracket v ^ (-d)) := by
  obtain ⟨C, hC, hc⟩ := ordered_plane hm hj hne
  refine ⟨C * ε ^ α, by positivity, ?_⟩
  intro T t ht x v
  have hv := bracket_pos v
  have hs := timeScale_pos ht
  refine (hc hε ht x v).enlarge ?_
  refine (mul_le_mul_of_nonneg_left (plane_trade hε ht hα hα' v) (by positivity)).trans ?_
  calc
    _ = C * ε ^ α * timeScale T t ^ (-α) *
        bracket v ^ ((-m + max (3 - j) 0) + -(α * (1 + transportB))) := by
      rw [Real.rpow_add hv (_ + _) (-(_ * _))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (bracket_one _) (by linarith)) (by positivity)

end BoltzmannBlowup.Fluid.Gain
