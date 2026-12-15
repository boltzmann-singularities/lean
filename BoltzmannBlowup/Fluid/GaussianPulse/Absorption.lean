module

public import BoltzmannBlowup.Fluid.GaussianPulse.Transport
public import BoltzmannBlowup.Regularity.Weights

/-!
# Rapid velocity decay on local position sets

For (3.4) (`eq:pulse`), before the focusing time every power
of the velocity or the dyadic parameter is absorbed by any fixed
fraction of the Gaussian. This gives the domination for the spatial
moments in (3.5), `eq:free`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

private theorem pre_focus {ε T t : ℝ} (hε : 0 < ε) (ht : t < T) (R : ℝ) :
    ∃ B ≥ (1:ℝ), ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ≤ B * (1 + ‖Y ε T t x v‖) := by
  let a := (T-t)/ε
  have ha : 0 < a := div_pos (sub_pos.mpr ht) hε
  refine ⟨1 + (1 + |R|) / a, le_add_of_nonneg_right (by positivity), fun x v hx => ?_⟩
  have h : a * ‖v‖ ≤ ‖Y ε T t x v‖ + ‖x‖ := by
    simpa only [Y,freeX,show (T-t)/ε = a from rfl,add_sub_cancel_left,
      norm_smul_of_nonneg ha.le] using norm_sub_le (x + a • v) x
  have hv : ‖v‖ ≤ (1 + |R|) / a * (1 + ‖Y ε T t x v‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith only [h,hx,le_abs_self R, mul_nonneg (abs_nonneg R) (norm_nonneg (Y ε T t x v))]
  refine (bracket_le _).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_right (norm_nonneg _)) hv

private theorem shell_radius {ε : ℝ} (hε : 0 < ε) (n : ℕ) (v : Vel)
    (hv : velocity ε n / 2 ≤ ‖v‖) :
    sc n 1 ≤ 2 / ε * bracket v := by
  have h := mul_le_mul_of_nonneg_left
    (sc_le n (by norm_num [speedPower] : 1 ≤ 1+speedPower)) hε.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  unfold velocity at hv
  linarith only [h,hv,norm_le_bracket v]

/-- Arbitrary dyadic and velocity powers can be absorbed before time $T$.
The constant is local in position. -/
theorem absorb {ε T t δ : ℝ} (hε : 0 < ε) (ht : t < T) (hδ : 0 < δ)
    (a R : ℝ) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ n x v, ‖x‖ ≤ R → velocity ε n / 2 ≤ ‖v‖ →
      sc n a * bracket v ^ k * Real.exp (-δ * ‖Y ε T t x v‖^2) ≤ C := by
  obtain ⟨m,hm⟩ := exists_nat_gt a
  obtain ⟨B,hB,hb⟩ := pre_focus hε ht R
  obtain ⟨D,hD,hd⟩ := BoltzmannBlowup.Regular.poly_exp (m+k) hδ
  refine ⟨(2/ε)^m * B^(m+k) * D, by positivity, fun n x v hx hv => ?_⟩
  have hp := bracket_pos v
  have hs : sc n a ≤ (2 / ε * bracket v)^m := by
    refine (sc_le n hm.le).trans ?_
    simpa only [sc_pow, one_mul] using
      pow_le_pow_left₀ (sc_nonneg n 1) (shell_radius hε n v hv) m
  have h₁ : sc n a * bracket v ^ k ≤ (2/ε)^m * B^(m+k) *
      ((1 + ‖Y ε T t x v‖)^(m+k)) := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ bracket v ^ k)).trans ?_
    rw [mul_pow, mul_assoc, ← pow_add, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (hb x v hx) _) (by positivity)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hd _ (norm_nonneg _)) (by positivity))
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc D, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

end BoltzmannBlowup.Fluid.GaussianPulse
