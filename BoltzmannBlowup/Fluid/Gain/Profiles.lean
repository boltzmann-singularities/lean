module

public import BoltzmannBlowup.Fluid.Gain.Scale
public import BoltzmannBlowup.Fluid.Gain.Radial

/-!
# Spatial decay and the broad weight

Section 4, `eq:mass` (4.2). We use the auxiliary seven-power profile
`loose` after extracting spatial decay. Theorems `broad_mass`,
`broad_flight` and `narrow_flight` give the integral and characteristic
bounds of the section.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

namespace BoltzmannBlowup.Fluid.Gain

/-- The narrow profile retaining seven spatial powers. -/
def loose (ε T j t : ℝ) (x v : Vel) :=
  bracket v ^ (-j) * bracket ((bracket v ^ transportB) • Y ε T t x v) ^ (-(7 : ℝ))

/-- Measurability of the seven-power profile in velocity. -/
theorem measurable_loose (ε T j t : ℝ) (x : Vel) : Measurable (loose ε T j t x) := by
  unfold loose bracket Y freeX
  fun_prop

/-- The seven-power profile is positive. -/
theorem loose_pos (ε T j t : ℝ) (x v : Vel) : 0 < loose ε T j t x v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- Measurability of the narrow profile in velocity. -/
theorem measurable_narrow (ε T j t : ℝ) (x : Vel) : Measurable (narrow ε T j t x) := by
  unfold narrow bracket Y freeX
  fun_prop

/-- Positivity of the narrow profile. -/
theorem narrow_pos (ε T j t : ℝ) (x v : Vel) : 0 < narrow ε T j t x v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- Positivity of the broad profile. -/
theorem broad_pos (h μ : ℝ) (x v : Vel) : 0 < broad h μ x v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- Measurability of the broad profile in velocity. -/
theorem measurable_broad (h μ : ℝ) (x : Vel) : Measurable (broad h μ x) := by
  unfold broad bracket
  fun_prop

/-- Measurability of the transported envelope in velocity. -/
theorem measurable_envelope (ε T t : ℝ) (x : Vel) : Measurable (envelope ε T t x) := by
  unfold envelope
  exact (measurable_narrow _ _ _ _ _).add (by unfold bracket; fun_prop)

/-- Positivity of the transported envelope. -/
theorem envelope_pos (ε T t : ℝ) (x v : Vel) : 0 < envelope ε T t x v :=
  add_pos (narrow_pos _ _ _ _ _ _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- Drop one spatial power. -/
theorem narrow_le_loose (ε T j t : ℝ) (x v : Vel) :
    narrow ε T j t x v ≤ loose ε T j t x v :=
  mul_le_mul_of_nonneg_left (decay_mono (by norm_num : (7 : ℝ) ≤ 8) _)
    (Real.rpow_nonneg (bracket_pos _).le _)

/-- Polynomial upper bound for the narrow weight. -/
theorem narrow_le (ε T j t : ℝ) (x v : Vel) : narrow ε T j t x v ≤ bracket v ^ (-j) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos _).le _)
    (decay_le_one (by norm_num : (0 : ℝ) ≤ 8) _)

/-- Polynomial upper bound for the broad weight. -/
theorem broad_le {μ : ℝ} (hμ : 0 ≤ μ) (h : ℝ) (x v : Vel) :
    broad h μ x v ≤ bracket v ^ (-h) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos _).le _) (decay_le_one hμ _)

/-- The bracket is monotone with respect to Euclidean length. -/
theorem bracket_mono {v z : Vel} (h : ‖v‖ ≤ ‖z‖) : bracket v ≤ bracket z :=
  Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _)

/-- Increasing the width multiplier increases the bracket. -/
theorem bracket_smul_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (y : Vel) :
    bracket (a • y) ≤ bracket (b • y) := by
  apply bracket_mono
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (ha.trans hab)]
  exact mul_le_mul_of_nonneg_right hab (norm_nonneg _)

/-- The characteristic centre gives a smaller bracket than the one in
the narrow weight. -/
theorem bracket_le_narrow_bracket (ε T t : ℝ) (x z : Vel) :
    bracket (Y ε T t x z) ≤ bracket ((bracket z ^ transportB) • Y ε T t x z) := by
  simpa only [one_smul] using bracket_smul_mono zero_le_one
    (Real.one_le_rpow (bracket_one z) transportB_pos.le) (Y ε T t x z)

/-- Recover one part of a spatial weight at the expense of one power. -/
theorem extract_decay {a X c d μ : ℝ} (ha : 1 ≤ a) (hX : 0 < X) (hc : 0 < c)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (h : X ≤ c * a) :
    a ^ (-d) ≤ c ^ μ * X ^ (-μ) * a ^ (1 - d) := by
  have hp := zero_lt_one.trans_le ha
  calc
    _ = a ^ (-μ) * a ^ (μ - d) := by
      rw [← Real.rpow_add hp, show -μ + (μ - d) = -d by ring]
    _ ≤ _ := mul_le_mul (decay_compare hX hp hc hμ h)
      (Real.rpow_le_rpow_of_exponent_le ha (sub_le_sub_right hμ' d))
      (by positivity) (by positivity)

/-- The scaled spatial bracket can absorb a velocity factor. -/
theorem bracket_scaled_ge (x z : Vel) :
    bracket x ≤ bracket z * bracket ((bracket z)⁻¹ • x) := by
  have hz := bracket_pos z
  apply le_of_sq_le_sq _ (mul_nonneg hz.le (bracket_pos _).le)
  rw [bracket_sq x, mul_pow, bracket_sq ((bracket z)⁻¹ • x), norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hz).le, mul_add, mul_one, ← mul_pow,
    ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  exact add_le_add_left (by rw [bracket_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) _

/-- The broad mass estimate in (4.2), for every admissible spatial power. -/
theorem broad_mass {h μ : ℝ} (hμ : 0 ≤ μ) (hh : 3 + μ < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, IntegralBound volume (broad h μ x) (C * bracket x ^ (-μ)) := by
  obtain ⟨C, hC, hc⟩ := polynomial_mass (show 3 < h - μ by linarith)
  refine ⟨C, hC, fun x => ?_⟩
  rw [mul_comm]
  refine hc.dom (Real.rpow_nonneg (bracket_pos x).le _) fun z => ?_
  rw [abs_of_pos (broad_pos _ _ _ _), broad]
  have hz := bracket_pos z
  calc
    _ ≤ bracket z ^ (-h) * (bracket z ^ μ * bracket x ^ (-μ)) :=
      mul_le_mul_of_nonneg_left (decay_compare (bracket_pos x) (bracket_pos _) hz hμ
        (bracket_scaled_ge x z)) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hz, show -h + μ = -(h - μ) by ring, mul_comm]

/-- The narrow weight is invariant along a flight. -/
theorem narrow_flight (ε T j t s : ℝ) (x v : Vel) :
    narrow ε T j s (freeX ε (s - t) x v) v = narrow ε T j t x v := by
  have he : Y ε T s (freeX ε (s - t) x v) v = Y ε T t x v := by
    unfold Y freeX
    rw [add_assoc, ← add_smul, ← add_div, show s - t + (T - s) = T - t by ring]
  rw [narrow, he, narrow]

/-- The transported envelope is invariant along a flight. -/
theorem envelope_flight (ε T t s : ℝ) (x v : Vel) :
    envelope ε T s (freeX ε (s - t) x v) v = envelope ε T t x v := by
  rw [envelope, narrow_flight, envelope]

/-- A broad weight changes by a bounded factor over a bounded flight. -/
theorem broad_flight {μ ε t L : ℝ} (hμ : 0 ≤ μ) (ht : |t / ε| ≤ L) (h : ℝ) (x v : Vel) :
    broad h μ (freeX ε t x v) v ≤ (1 + L) ^ μ * broad h μ x v := by
  let A := (bracket v)⁻¹ • freeX ε t x v
  let X := (bracket v)⁻¹ • x
  have hv := bracket_pos v
  have hL : 0 ≤ L := (abs_nonneg _).trans ht
  have hs : ‖A - X‖ ≤ L := by
    unfold A X freeX
    rw [smul_add, add_sub_cancel_left, smul_comm, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hv).le, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((inv_mul_le_iff₀ hv).mpr
      (by rw [mul_one]; exact norm_le_bracket _))).trans ht
  have hc : bracket X ≤ (1 + L) * bracket A := by
    linarith only [bracket_triangle X A, hs,
      mul_le_mul_of_nonneg_left (bracket_one A) hL]
  unfold broad
  rw [mul_left_comm ((1 + L) ^ μ)]
  exact mul_le_mul_of_nonneg_left
    (decay_compare (bracket_pos X) (bracket_pos A) (by positivity) hμ hc)
    (Real.rpow_nonneg hv.le _)

end BoltzmannBlowup.Fluid.Gain
