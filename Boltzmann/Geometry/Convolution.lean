module

public import Boltzmann.Geometry.Basic
public import Boltzmann.Data.Tail
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spatial convolution on the time slab

Section 3, `eq:conv` (3.5). A two-term majorant using `X_le_H_add_uV` avoids
splitting the integral into large and small positions. Its second term
contains the full Jacobian u³ and vanishes when t = 1. The estimate
`convolution_le` applies for any spatial exponent at least p, including
the reduced exponent used for moments in Section 5.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Filter

/-- The total mass of the bracket tail of exponent p. -/
def tailMass (p : ℝ) : ℝ := ∫ z : Vel, bracket z ^ (-p)

/-- Nonnegativity of the velocity integral. -/
theorem tailMass_nonneg (p : ℝ) : 0 ≤ tailMass p :=
  integral_nonneg fun z => Real.rpow_nonneg (bracket_pos z).le _

/-- Absolute convergence of the rescaled spatial tail, including the focus. -/
theorem integrable_scaled_tail {p : ℝ} (hp : 3 < p) (t : ℝ) (x : Vel) :
    Integrable (fun z : Vel => |1 - t| ^ 3 * H t x z ^ (-p)) := by
  by_cases h : 1 - t = 0
  · simp [h]
  exact ((integrable_comp_smul_iff volume _ h).mpr
    ((integrable_bracket_rpow_neg hp).comp_add_left x)).const_mul _

/-- The full Jacobian cancels the scaling of the integral. -/
theorem integral_H (p t : ℝ) (x : Vel) :
    (∫ z : Vel, H t x z ^ (-p)) = (|1 - t| ^ 3)⁻¹ * tailMass p := by
  unfold H Y tailMass
  rw [Measure.integral_comp_smul volume (fun z : Vel => bracket (x + z) ^ (-p)) (1 - t),
    show Module.finrank ℝ Vel = 3 by simp [Vel], abs_inv, abs_pow, smul_eq_mul,
    integral_add_left_eq_self (fun z : Vel => bracket z ^ (-p))]

/-- The rescaled spatial tail has uniformly bounded total mass. -/
theorem integral_scaled_tail_le (p t : ℝ) (x : Vel) :
    (∫ z : Vel, |1 - t| ^ 3 * H t x z ^ (-p)) ≤ tailMass p := by
  rw [integral_const_mul, integral_H, ← mul_assoc]
  by_cases h : 1 - t = 0
  · simpa [h] using tailMass_nonneg p
  rw [mul_inv_cancel₀ (by positivity), one_mul]

/-- The weighted phase profile is integrable on each velocity slice. -/
theorem integrable_weight {p b : ℝ} (hp : 3 < p) (hb : 0 ≤ b) (t : ℝ) (x : Vel) :
    Integrable (fun z : Vel => bracket z ^ (-p) * H t x z ^ (-b)) := by
  refine (integrable_bracket_rpow_neg hp).mono' (by unfold H Y bracket; fun_prop)
    (Eventually.of_forall fun z => ?_)
  have hU := bracket_pos z
  have hK : 0 < H t x z := bracket_pos _
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by linarith))

/-- A pointwise bound whose two terms have the same uniform integral bound. -/
theorem convolution_majorant {p b t : ℝ} (hp : 3 < p) (hb : p ≤ b)
    (ht : |1 - t| ≤ 1) (x z : Vel) :
    bracket x ^ p * (bracket z ^ (-p) * H t x z ^ (-b)) ≤
      (2 : ℝ) ^ p * (bracket z ^ (-p) + |1 - t| ^ 3 * H t x z ^ (-p)) := by
  have hU := bracket_pos z
  have hK : 0 < H t x z := bracket_pos _
  have hX := bracket_pos x
  have hp' : 0 < p := by linarith
  have hK' : H t x z ^ (-b) ≤ H t x z ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (neg_le_neg hb)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hK' (Real.rpow_nonneg hU.le (-p))) (by positivity)).trans ?_
  rw [mul_add]
  rcases le_total (|1 - t| * bracket z) (H t x z) with hz | hz
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h := Real.rpow_le_rpow hX.le
      (show bracket x ≤ 2 * H t x z by linarith only [hz, X_le_H_add_uV t x z]) hp'.le
    rw [Real.mul_rpow (by norm_num) hK.le] at h
    rw [Real.rpow_neg hK.le]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    field_simp
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h := Real.rpow_le_rpow hX.le
      (show bracket x ≤ 2 * (|1 - t| * bracket z) by linarith only [hz, X_le_H_add_uV t x z])
      hp'.le
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (abs_nonneg _) hU.le] at h
    have hu : |1 - t| ^ p ≤ |1 - t| ^ 3 := by
      rcases (abs_nonneg (1 - t)).eq_or_lt with he|hu
      · rw [← he, Real.zero_rpow hp'.ne', zero_pow (by decide : 3 ≠ 0)]
      simpa using Real.rpow_le_rpow_of_exponent_ge hu ht hp.le
    rw [Real.rpow_neg hU.le]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    calc
      _ = (2 : ℝ) ^ p * (|1 - t| ^ p * H t x z ^ (-p)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity))
        (by positivity)

/-- Section 3, `eq:conv`, valid for any b ≥ p > 3. -/
theorem convolution_le {p b t : ℝ} (hp : 3 < p) (hb : p ≤ b) (ht : |1 - t| ≤ 1)
    (x : Vel) :
    (∫ z : Vel, bracket z ^ (-p) * H t x z ^ (-b)) ≤
      ((2 : ℝ) ^ p * (tailMass p + tailMass p)) * bracket x ^ (-p) := by
  have hU := integrable_bracket_rpow_neg hp
  have hK := integrable_scaled_tail hp t x
  have h := integral_mono ((integrable_weight hp (show 0 ≤ b by linarith) t x).const_mul
    (bracket x ^ p)) ((hU.add hK).const_mul ((2 : ℝ) ^ p)) (convolution_majorant hp hb ht x)
  simp only [integral_const_mul, Pi.add_apply, integral_add hU hK] at h
  rw [Real.rpow_neg (bracket_pos x).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos x) _), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (by simpa only [integral_const_mul] using integral_scaled_tail_le p t x)) (by positivity))

/-- The convolution estimate for the specific weight of `eq:data`. -/
theorem integral_W_le {p t : ℝ} (hp : 3 < p) (ht : |1 - t| ≤ 1) (x : Vel) :
    (∫ z : Vel, W p t x z) ≤ ((2 : ℝ) ^ p * (tailMass p + tailMass p)) * bracket x ^ (-p) :=
  convolution_le hp (show p ≤ m p by unfold m; linarith) ht x

end Boltzmann.Geometry
