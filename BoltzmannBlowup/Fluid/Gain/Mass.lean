module

public import BoltzmannBlowup.Fluid.Gain.Profiles

/-!
# The mass of the narrow component

Section 4, `eq:mass` (4.2). At the scale `velocityScale` we use the
volume bound below the scale and the change to a translated spatial
variable above it. This proves `loose_mass` and `narrow_mass` for all
exponents between the width exponent and three, in particular for
the three indices in the paper and for the second moment on shorter
intervals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

namespace BoltzmannBlowup.Fluid.Gain

private theorem loose_spatial {ε T t R B K : ℝ} (hR : 0 < R) (hK : 1 ≤ K)
    (hflight : |(T - t) / ε| * R ≤ B) (j : ℝ) (x z : Vel) (hz : bracket z ≤ K * R) :
    loose ε T j t x z ≤ (1 + B) ^ transportB * bracket x ^ (-transportB) *
      (K ^ transportB * bracket z ^ (-j) *
        bracket ((bracket z ^ transportB) • Y ε T t x z) ^ (-(6 : ℝ))) := by
  let A := bracket ((bracket z ^ transportB) • Y ε T t x z)
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) hR.le).trans hflight
  have hK' := zero_lt_one.trans_le hK
  have hA : 1 ≤ A := bracket_one _
  have hs : ‖Y ε T t x z - x‖ ≤ B * K := by
    rw [Y, freeX, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |(T - t) / ε| * (K * R) := mul_le_mul_of_nonneg_left
        ((norm_le_bracket z).trans hz) (abs_nonneg _)
      _ = |(T - t) / ε| * R * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hflight hK'.le
  have hcmp : bracket x ≤ (1 + B) * K * A := by
    have hu : bracket (Y ε T t x z) ≤ A := bracket_le_narrow_bracket _ _ _ _ _
    calc
      _ ≤ B * K + A := (bracket_triangle x (Y ε T t x z)).trans (add_le_add hs hu)
      _ ≤ B * K * A + K * A := add_le_add (le_mul_of_one_le_right (by positivity) hA)
        (le_mul_of_one_le_left (zero_le_one.trans hA) hK)
      _ = _ := by ring
  have he := extract_decay (d := 7) hA (bracket_pos x) (by positivity) transportB_pos.le
    transportB_lt_one.le hcmp
  rw [show (1 : ℝ) - 7 = -6 by norm_num, Real.mul_rpow (by positivity) hK'.le] at he
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (bracket_pos z).le (-j))).trans_eq
    (by unfold A; ring)

private theorem exterior_velocity {j Z R : ℝ} (hj : transportB ≤ j) (hR : 0 < R)
    (hz : R ≤ Z) : (Z / R) ^ transportB * Z ^ (-j) ≤ R ^ (-j) := by
  have hZ := hR.trans_le hz
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hR).mpr hz) hj) (by positivity :
      0 ≤ Z ^ (-j))).trans_eq ?_
  rw [Real.div_rpow hZ.le hR.le, Real.rpow_neg hZ.le, Real.rpow_neg hR.le]
  field_simp

private theorem loose_split {ε T t R B j : ℝ} (hR : 0 < R)
    (hflight : |(T - t) / ε| * R ≤ B) (hj : transportB ≤ j)
    (x z : Vel) (hz₀ : z ≠ 0) :
    loose ε T j t x z ≤ (1 + B) ^ transportB * bracket x ^ (-transportB) *
      (innerPower j R z + R ^ (-j) *
        bracket ((R ^ transportB) • Y ε T t x z) ^ (-(6 : ℝ))) := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) hR.le).trans hflight
  have hx := bracket_pos x
  have hz := bracket_pos z
  have hA := bracket_pos ((R ^ transportB) • Y ε T t x z)
  rcases le_total (bracket z) R with h | h
  · have hs := loose_spatial hR le_rfl hflight j x z (by rwa [one_mul])
    rw [Real.one_rpow, one_mul] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [innerPower, ite_eq_left ((norm_le_bracket z).trans h)]
    exact (mul_le_of_le_one_right (by positivity)
      (decay_le_one (by norm_num : (0 : ℝ) ≤ 6) _)).trans
        (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz₀) (norm_le_bracket z)
          (neg_nonpos.mpr (transportB_pos.le.trans hj)))
  · have hs := loose_spatial hR ((one_le_div hR).mpr h) hflight j x z
      (le_of_eq (div_mul_cancel₀ _ hR.ne').symm)
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_add_of_nonneg_of_le (inner_power_nonneg _ _ _) ?_
    have hZ := Real.rpow_le_rpow hR.le h transportB_pos.le
    have hm := bracket_smul_mono (by positivity) hZ (Y ε T t x z)
    exact mul_le_mul (exterior_velocity hj hR h)
      (Real.rpow_le_rpow_of_nonpos hA hm (by norm_num))
      (Real.rpow_nonneg (bracket_pos _).le _) (by positivity)

private theorem affine_profile {ε T t D : ℝ} (hε : 0 < ε) (hne : t ≠ T)
    (hd : IntegralBound volume (fun z : Vel => bracket z ^ (-(6 : ℝ))) D) (x : Vel) :
    IntegralBound volume (fun z => bracket ((velocityScale T t ^ transportB) • Y ε T t x z)
      ^ (-(6 : ℝ))) ((ε * velocityScale T t) ^ 3 * D) := by
  have hR := zero_lt_one.trans_le (velocityScale_one hne)
  have hr : velocityScale T t ^ transportB * ((T - t) / ε) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hR _).ne' (div_ne_zero (sub_ne_zero.mpr hne.symm) hε.ne')
  have hi := hd.affine ((velocityScale T t ^ transportB) • x) hr
  rw [show Module.finrank ℝ Vel = 3 by simp [Vel]] at hi
  simp only [Y, freeX, smul_add, smul_smul]
  exact hi.enlarge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (flight_scale_inverse hε hne) _) hd.nonneg)

/-- The velocity mass estimate with seven powers of spatial decay. -/
theorem loose_mass {ε T j : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hj₀ : transportB ≤ j) (hj : j < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (loose ε T j t x)
        (C * bracket x ^ (-transportB) * velocityScale T t ^ (3 - j)) := by
  obtain ⟨D, hD, hd⟩ := polynomial_mass (show (3 : ℝ) < 6 by norm_num)
  let B := (T + 1) / ε
  have hB : 0 < B := by unfold B; positivity
  have hj' := sub_pos.mpr hj
  refine ⟨(1 + B) ^ transportB * (4 * π / (3 - j) + ε ^ 3 * D), by positivity,
    fun t ht hne x => ?_⟩
  have hR := zero_lt_one.trans_le (velocityScale_one hne)
  have hx := bracket_pos x
  have ha := (affine_profile hε hne hd x).const_mul
    (Real.rpow_nonneg hR.le (-j))
  have hc := (inner_power_bound hj hR).add ha (measurable_inner_power j _)
  have hh := hc.const_mul (show 0 ≤ (1 + B) ^ transportB * bracket x ^ (-transportB)
    by positivity)
  refine (hh.mono_ae ?_).enlarge (le_of_eq ?_)
  · filter_upwards [volume.ae_ne (0 : Vel)] with z hz
    rw [abs_of_pos (loose_pos _ _ _ _ _ _)]
    exact (loose_split hR (flight_scale_upper hε hT ht hne) hj₀ x z hz).trans
      (le_abs_self _)
  · rw [show velocityScale T t ^ (3 - j) =
        velocityScale T t ^ 3 * velocityScale T t ^ (-j) by
        rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_ofNat]]
    ring

/-- Narrow mass in (4.2), with the explicit exponent of the time distance.
The range includes the three indices of the paper and the index p−2. -/
theorem narrow_mass {ε T j : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hj₀ : transportB ≤ j) (hj : j < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x,
      IntegralBound volume (narrow ε T j t x) (C * bracket x ^ (-transportB) *
        timeScale T t ^ (-(3 - j) / (1 + transportB))) := by
  obtain ⟨C, hC, hc⟩ := loose_mass hε hT hj₀ hj
  refine ⟨C, hC, fun t ht hne x => ?_⟩
  rw [← velocityScale_pow hne]
  exact (hc t ht hne x).mono fun z => by
    rw [abs_of_pos (narrow_pos _ _ _ _ _ _)]
    exact narrow_le_loose _ _ _ _ _ _

end BoltzmannBlowup.Fluid.Gain
