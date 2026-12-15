module

public import BoltzmannBlowup.Fluid.Gain.Profiles

/-!
# Extracting the spatial weight from a collision

Section 4, `eq:gain` (4.1) and `eq:plane` (4.3). We keep separate
the decay supplied by each of the two inputs. The product estimate
`mixed_product` transfers the total spatial cost to the faster
velocity and leaves seven powers in each narrow component.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)

namespace BoltzmannBlowup.Fluid.Gain

/-- A narrow profile plus a broad spatial background. -/
def mixed (ε T j h μ t : ℝ) (x v : Vel) :=
  narrow ε T j t x v + broad h μ x v

/-- Profile left after extraction of the spatial decay. -/
def reduced (ε T j h t : ℝ) (x v : Vel) :=
  loose ε T j t x v + bracket v ^ (-h)

/-- Measurability of the sum of profiles. -/
theorem measurable_mixed (ε T j h μ t : ℝ) (x : Vel) :
    Measurable (mixed ε T j h μ t x) :=
  (measurable_narrow _ _ _ _ _).add (measurable_broad _ _ _)

/-- Measurability of the reduced sum of profiles. -/
theorem measurable_reduced (ε T j h t : ℝ) (x : Vel) :
    Measurable (reduced ε T j h t x) := by
  unfold reduced
  exact (measurable_loose _ _ _ _ _).add (by unfold bracket; fun_prop)

/-- Positivity of the sum of profiles. -/
theorem mixed_pos (ε T j h μ t : ℝ) (x v : Vel) : 0 < mixed ε T j h μ t x v :=
  add_pos (narrow_pos _ _ _ _ _ _) (broad_pos _ _ _ _)

/-- Positivity of the reduced sum of profiles. -/
theorem reduced_pos (ε T j h t : ℝ) (x v : Vel) : 0 < reduced ε T j h t x v :=
  add_pos (loose_pos _ _ _ _ _ _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- The undifferentiated transported envelope as a mixed profile. -/
theorem mixed_eq_envelope (ε T t : ℝ) (x : Vel) :
    mixed ε T decayP (9 / 2) 0 t x = envelope ε T t x := by
  funext v
  simp only [mixed, broad, envelope, neg_zero, Real.rpow_zero, mul_one, neg_div]

private theorem scale_spatial {U L : ℝ} (v x : Vel) (h₁ : 1 ≤ U)
    (hv : bracket v ≤ 2 * U) {A : ℝ} (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ (1 + L) * U * A) :
    bracket ((bracket v)⁻¹ • x) ≤ ((3 + L) * U / bracket v) * A := by
  have hp := bracket_pos v
  have he := bracket_le_norm ((bracket v)⁻¹ • x)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_eq_div] at he
  refine he.trans ?_
  field_simp
  linarith only [hv, hx, mul_le_mul_of_nonneg_left hA (show 0 ≤ U by linarith)]

private theorem scale_narrow {ε T t U L : ℝ} (v x z : Vel) (h₁ : 1 ≤ U)
    (ht : |(T - t) / ε| ≤ L) (hv : bracket v ≤ 2 * U) (hz : bracket z ≤ U) :
    bracket ((bracket v)⁻¹ • x) ≤ ((3 + L) * U / bracket v) *
      bracket ((bracket z ^ transportB) • Y ε T t x z) := by
  let A := bracket ((bracket z ^ transportB) • Y ε T t x z)
  have hA : 1 ≤ A := bracket_one _
  have hL := (abs_nonneg _).trans ht
  refine scale_spatial v x h₁ hv hA ?_
  have hs : ‖x‖ ≤ A + |(T - t) / ε| * ‖z‖ := by
    have hy : ‖Y ε T t x z‖ ≤ A :=
      (norm_le_bracket _).trans (bracket_le_narrow_bracket _ _ _ _ _)
    have h := norm_sub_le (Y ε T t x z) (((T - t) / ε) • z)
    rw [show Y ε T t x z - ((T - t) / ε) • z = x by rw [Y, freeX, add_sub_cancel_right],
      norm_smul, Real.norm_eq_abs] at h
    exact h.trans (add_le_add_left hy _)
  have hu := mul_le_mul ht ((norm_le_bracket _).trans hz) (norm_nonneg _) hL
  have hU := zero_le_one.trans h₁
  calc
    _ ≤ A + L * U := hs.trans (add_le_add_right hu _)
    _ ≤ U * A + L * U * A :=
      add_le_add (le_mul_of_one_le_left (zero_le_one.trans hA) h₁)
        (le_mul_of_one_le_right (by positivity) hA)
    _ = _ := by ring

private theorem scale_broad {U L : ℝ} (v x z : Vel) (h₁ : 1 ≤ U)
    (hL : 0 ≤ L) (hv : bracket v ≤ 2 * U) (hz : bracket z ≤ U) :
    bracket ((bracket v)⁻¹ • x) ≤ ((3 + L) * U / bracket v) *
      bracket ((bracket z)⁻¹ • x) := by
  refine scale_spatial v x h₁ hv (bracket_one _) ?_
  exact ((norm_le_bracket x).trans (bracket_scaled_ge x z)).trans
    (mul_le_mul_of_nonneg_right (hz.trans
      (le_mul_of_one_le_left (zero_le_one.trans h₁) (le_add_of_nonneg_right hL)))
        (bracket_pos _).le)

private theorem mixed_spatial {ε T t μ U L : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1)
    (j h : ℝ) (v x z : Vel) (h₁ : 1 ≤ U) (ht : |(T - t) / ε| ≤ L)
    (hv : bracket v ≤ 2 * U) (hz : bracket z ≤ U) :
    mixed ε T j h μ t x z ≤ ((3 + L) * U / bracket v) ^ μ *
      bracket ((bracket v)⁻¹ • x) ^ (-μ) * reduced ε T j h t x z := by
  have hL := (abs_nonneg _).trans ht
  have hU := zero_lt_one.trans_le h₁
  have hZ := bracket_pos z
  have hV := bracket_pos v
  have hc : 0 < (3 + L) * U / bracket v := by positivity
  have hn := extract_decay (d := 8) (bracket_one _) (bracket_pos _) hc hμ hμ'
    (scale_narrow v x z h₁ ht hv hz)
  rw [show (1 : ℝ) - 8 = -7 by norm_num] at hn
  have hb := decay_compare (bracket_pos _) (bracket_pos _) hc hμ
    (scale_broad v x z h₁ hL hv hz)
  unfold mixed reduced narrow loose broad
  rw [mul_add, mul_left_comm _ (bracket z ^ (-j)), mul_comm _ (bracket z ^ (-h))]
  exact add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))

private theorem reduced_shift (ε T j h β t : ℝ) (x v : Vel) :
    bracket v ^ β * reduced ε T j h t x v = reduced ε T (j - β) (h - β) t x v := by
  unfold reduced loose
  rw [mul_add, ← mul_assoc, ← Real.rpow_add (bracket_pos v), ← Real.rpow_add (bracket_pos v),
    show β + -j = -(j - β) by ring, show β + -h = -(h - β) by ring]

/-- Extract the spatial decay from the two inputs in an ordered collision,
charging the resulting loss of velocity powers only to the faster one. -/
theorem mixed_product {ε T t μ ν L : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1)
    (hν : 0 ≤ ν) (hν' : ν ≤ 1) (j h i l : ℝ) (x v u z : Vel)
    (ht : |(T - t) / ε| ≤ L) (hv : bracket v ≤ 2 * bracket u) (hz : bracket z ≤ bracket u) :
    mixed ε T j h μ t x u * mixed ε T i l ν t x z ≤
      ((3 + L) ^ (μ + ν) * broad (μ + ν) (μ + ν) x v) *
        (reduced ε T (j - (μ + ν)) (h - (μ + ν)) t x u * reduced ε T i l t x z) := by
  have h₁ := mixed_spatial hμ hμ' j h v x u (bracket_one u) ht hv le_rfl
  have h₂ := mixed_spatial hν hν' i l v x z (bracket_one u) ht hv hz
  refine (mul_le_mul h₁ h₂ (mixed_pos _ _ _ _ _ _ _ _).le
    ((mixed_pos _ _ _ _ _ _ _ _).le.trans h₁)).trans_eq ?_
  have hL := (abs_nonneg _).trans ht
  have hU := bracket_pos u
  have hV := bracket_pos v
  have hX := bracket_pos ((bracket v)⁻¹ • x)
  have hc : 0 < (3 + L) * bracket u / bracket v := by positivity
  rw [← reduced_shift, broad]
  have he : ((3 + L) * bracket u / bracket v) ^ μ *
      ((3 + L) * bracket u / bracket v) ^ ν =
      (3 + L) ^ (μ + ν) * bracket u ^ (μ + ν) * bracket v ^ (-(μ + ν)) := by
    rw [← Real.rpow_add hc, Real.div_rpow (by positivity) hV.le,
      Real.mul_rpow (by positivity) hU.le, Real.rpow_neg hV.le, div_eq_mul_inv]
  rw [mul_mul_mul_comm _ (reduced _ _ _ _ _ _ _), mul_mul_mul_comm _ (_ ^ (-μ)), he,
    ← Real.rpow_add hX, neg_add]
  ring

end BoltzmannBlowup.Fluid.Gain
