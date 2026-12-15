module

public import BoltzmannBlowup.Regularity.Data
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Local rapid velocity decay after Remark 2

For (1.2), `eq:datum`, a compact set of positions bounds the phase
radius by a constant times `1 + ‖x + v‖`. The Gaussian then absorbs
arbitrarily many powers of the velocity and any fixed number of phase
derivatives. This complements `datum_spatial_max`, whose maximizing
position `x = -v` escapes every compact set.

Main declarations `datum_weighted_derivative_bound` and `datum_rapid_decay`.
-/

@[expose] public section
noncomputable section

open Filter
open BoltzmannBlowup.Regular

namespace BoltzmannBlowup

private theorem radius_gaussian_bounded {K : Set Vel} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : Vel,
      radius (x,v) ^ n * Real.exp (-(1/2 : ℝ) * ‖Y (x,v)‖ ^ 2) ≤ C := by
  obtain ⟨R, hR, h⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨A, hA, ha⟩ := poly_exp n (by norm_num : (0 : ℝ) < 1/2)
  refine ⟨(R + 2) ^ n * A, by positivity, fun x hx v => ?_⟩
  have ht : ‖v‖ ≤ ‖Y (x,v)‖ + ‖x‖ := by
    simpa only [Y, add_sub_cancel_left] using norm_sub_le (x + v) x
  have hr : radius (x,v) ≤ (R + 2) * (1 + ‖Y (x,v)‖) := by
    change 1 + ‖v‖ + ‖Y (x,v)‖ ≤ _
    nlinarith only [ht, h x hx, mul_nonneg hR.le (norm_nonneg (Y (x,v)))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (radius_pos _).le hr n)
    (Real.exp_pos _).le).trans ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (ha _ (norm_nonneg _)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- Every phase derivative of (1.2) is bounded after multiplication by
any nonnegative integral power of the velocity bracket, locally in position. -/
theorem datum_weighted_derivative_bound (k : Kernel) (d : ℝ) {K : Set Vel}
    (hK : IsCompact K) (j N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : Vel, bracket v ^ N *
      ‖iteratedFDeriv ℝ j (fun z : Phase => datum k d z.1 z.2) (x,v)‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := datum_op_norm k d j (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨B, hB, hb⟩ := radius_gaussian_bounded hK (N + j)
  refine ⟨A * B, by positivity, fun x hx v => ?_⟩
  let z : Phase := (x,v)
  have hr := radius_pos z
  have hv := bracket_pos v
  have ho : orderWeight k j z ≤ radius z ^ j := by
    have hu : radius z ^ cost k ≤ radius z := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (radius_one z) (cost_range k).2
    refine (div_le_self (by positivity) (one_le_pow₀ (radius_one z))).trans ?_
    exact pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) hu j
  have hp : bracket v ^ N * orderWeight k j z ≤ radius z ^ (N + j) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hv.le (bracket_le_radius z) N) ho
      (orderWeight_pos k j z).le (by positivity)
  refine (mul_le_mul_of_nonneg_left (ha z) (pow_nonneg hv.le N)).trans ?_
  unfold Z
  rw [zero_div, sub_zero, mul_left_comm, ← mul_assoc (bracket v ^ N)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans (hb x hx v)) hA

/-- Rapid decay in velocity after Remark 2. All orders of the full phase
derivative tend to zero uniformly on compact sets of positions, even
after multiplication by an arbitrary power of the velocity bracket. -/
theorem datum_rapid_decay (k : Kernel) (d : ℝ) {K : Set Vel}
    (hK : IsCompact K) (j N : ℕ) :
    TendstoUniformlyOn (fun v x : Vel => bracket v ^ N •
      iteratedFDeriv ℝ j (fun z : Phase => datum k d z.1 z.2) (x,v))
      (fun _ => 0) (Bornology.cobounded Vel) K := by
  obtain ⟨C, _, hC⟩ := datum_weighted_derivative_bound k d hK j (N + 1)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (C / ε))]
    with v hv x hx
  have hb := bracket_pos v
  have hv' : C / ε < bracket v := hv.trans_le
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
  rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (pow_nonneg hb.le _)]
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [← mul_assoc, ← pow_succ']
  exact (hC x hx v).trans_lt ((div_lt_iff₀ hε).mp hv')

end BoltzmannBlowup
