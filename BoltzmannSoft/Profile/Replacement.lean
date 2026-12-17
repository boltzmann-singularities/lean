module

public import BoltzmannSoft.Profile.PowerBounds
public import BoltzmannSoft.Profile.Samples
public import BoltzmannSoft.Mild.Equation

/-!
# Replacing the nonlinear density and relative speed

Section 2.5, proof of `eq:profile` (2.10). `IsMildFixedPoint.loss_approximation`
gives the O(d²) error from replacing the density by free transport,
and `ProfileError.radial_speed_cost` gives the O(d) error from
replacing the relative speed by the radial one on any exterior region.
These are unnormalised estimates, independent of the time remaining
to the focus. The main profile proof also obtains the limit directly
with both factors retained.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set

namespace BoltzmannSoft

namespace ProfileError

/-- The inner part of the error has an integrable translated singularity.
The exterior has the improvement r^(−κ) from (2.5). -/
def correctionWeight (k : Kernel) (v w : Vel) : ℝ :=
  (Metric.ball (0 : Vel) 4).indicator (speed k) (v - w) + 8 * powerTail (kappa k) w

/-- A common majorant for the correction at every observing velocity in the ball. -/
theorem correction_weight_bound (k : Kernel) {v : Vel} (hv : ‖v‖ ≤ 1) (w : Vel) :
    speed k (v - w) * bracket w ^ (-kappa k) * profile k w ≤ correctionWeight k v w := by
  have hB := Real.rpow_nonneg (bracket_pos w).le (-kappa k)
  unfold correctionWeight
  rcases le_total ‖w‖ 2 with hw | hw
  · have hm : v - w ∈ Metric.ball (0 : Vel) 4 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hv, hw, norm_sub_le v w]
    rw [indicator_of_mem hm]
    refine (mul_le_of_le_one_right (mul_nonneg (speed_nonneg ..) hB)
      (profile_le_one ..)).trans ?_
    exact (mul_le_of_le_one_right (speed_nonneg ..)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket w)
        (neg_nonpos.mpr (kappa_pos k).le))).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (powerTail_nonneg ..)))
  · have hr : 1 ≤ ‖w‖ := le_trans (by norm_num) hw
    have hbr := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hr)
      (norm_le_bracket w) (neg_nonpos.mpr (kappa_pos k).le)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (relative_speed_le k hv hw) hbr hB
        (mul_nonneg (by norm_num) (speed_nonneg ..))) (profile_pos ..).le).trans ?_
    rw [mul_assoc (8 : ℝ), mul_assoc (8 : ℝ), mul_right_comm (speed k w)]
    exact le_add_of_nonneg_of_le (indicator_nonneg (fun u _ => speed_nonneg k u) _)
      (mul_le_mul_of_nonneg_left (speed_profile_extra k (kappa_pos k) hr) (by norm_num))

/-- The integral of the error majorant does not depend on the observation point. -/
theorem correction_weight_integral (k : Kernel) (v : Vel) :
    Integrable (correctionWeight k v) ∧
      (∫ w, correctionWeight k v w) =
        (∫ w in Metric.ball (0 : Vel) 4, speed k w) + 8 * ∫ w, powerTail (kappa k) w := by
  have hi := ((speed_integrableOn_ball k 4).integrable_indicator measurableSet_ball).comp_sub_left v
  have hj := (powerTail_integrable (kappa_pos k)).const_mul 8
  refine ⟨hi.add hj, ?_⟩
  rw [show correctionWeight k v = fun w =>
    (Metric.ball (0 : Vel) 4).indicator (speed k) (v - w) + 8 * powerTail (kappa k) w from rfl,
    integral_add hi hj, integral_sub_left_eq_self, integral_indicator measurableSet_ball,
    integral_const_mul]

/-- The coefficient multiplying d² in the nonlinear replacement. -/
def correctionConstant (k : Kernel) : ℝ :=
  8 * SmallData.lineConstant k * ((∫ w in Metric.ball (0 : Vel) 4, speed k w) +
    8 * ∫ w, powerTail (kappa k) w)

/-- Integral comparison with a multiple of the fourth power tail. -/
theorem integral_le_powerTail {S : Set Vel} (hS : MeasurableSet S) {A : ℝ} (hA : 0 ≤ A)
    {F : Vel → ℝ} (h : ∀ w ∈ S, |F w| ≤ A * powerTail 1 w) :
    |∫ w in S, F w| ≤ A * ∫ w, powerTail 1 w := by
  have hi := (powerTail_integrable zero_lt_one).const_mul A
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (ae_of_all _ fun _ => mul_nonneg hA (powerTail_nonneg ..)))
  filter_upwards [ae_restrict_mem hS] with w hw
  rw [Real.norm_eq_abs]
  exact h w hw

/-- The free density with the radial speed has a genuine velocity integral
on either side of the focusing time. -/
theorem radial_free_integrable (k : Kernel) {d t : ℝ}
    (hd : 0 < d) (ht : t ≠ 1) (x : Vel) :
    Integrable (fun w => speed k w * free k d t x w) := by
  simpa only [speed, zero_sub, norm_neg] using
    (free_profile_control k hd).ball.loss_integrable ht x 0

/-- The unnormalised relative-speed replacement costs O(d), uniformly on
any measurable subset of ‖w‖ ≥ 2 at all observation points of speed at most one. -/
theorem radial_speed_cost (k : Kernel) {d t : ℝ} (hd : 0 < d) (ht : t ≠ 1) (x : Vel)
    {v : Vel} (hv : ‖v‖ ≤ 1) {S : Set Vel} (hS : MeasurableSet S)
    (hR : ∀ w ∈ S, 2 ≤ ‖w‖) :
    |(∫ w in S, speed k (v - w) * free k d t x w) -
      (∫ w in S, speed k w * free k d t x w)| ≤ 56 * d * ∫ w, powerTail 1 w := by
  have hi : Integrable (fun w => speed k (v - w) * free k d t x w) :=
    (free_profile_control k hd).ball.loss_integrable ht x v
  have hj := radial_free_integrable k hd ht x
  rw [← integral_sub hi.integrableOn hj.integrableOn]
  refine integral_le_powerTail hS (by positivity) (fun w hw => ?_)
  have hf : free k d t x w ≤ d * profile k w :=
    (free_le_envelope k hd.le t x w).trans
      (mul_le_mul_of_nonneg_left (envelope_le_profile ..) hd.le)
  rw [← sub_mul, abs_mul, abs_of_pos (show 0 < free k d t x w from datum_pos hd k _ _)]
  refine (mul_le_mul (relative_speed_error k hv (hR w hw)) hf
    (datum_pos hd k _ _).le (mul_nonneg (by positivity) (speed_nonneg ..))).trans ?_
  have h := speed_profile_extra k zero_lt_one (show 1 ≤ ‖w‖ by linarith only [hR w hw])
  rw [Real.rpow_neg_one] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 56 * d))
  rw [one_div]
  ring

end ProfileError

open ProfileError

/-- Before normalisation, replacing f by free transport in the frequency
costs O(d²), uniformly throughout the interval away from the exceptional time. -/
theorem IsMildFixedPoint.loss_approximation {k : Kernel} {f : Gas} {d t : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (ht : 0 ≤ t) (ht' : t ≠ 1)
    (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1) (hT : inTime k t) :
    |loss k f t x v - loss k (free k d) t x v| ≤ correctionConstant k * d ^ 2 := by
  let C := 8 * SmallData.lineConstant k * d ^ 2
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (by norm_num) (SmallData.lineConstant_pos k).le) (sq_nonneg _)
  obtain ⟨hm, he⟩ := correction_weight_integral k v
  have hi := hf.1.loss_integrable ht' x v
  have hj := (free_profile_control k hd).ball.loss_integrable ht' x v
  rw [loss, loss, ← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hm.const_mul C) ?_).trans_eq ?_
  · refine ae_of_all _ fun w => ?_
    have ha : |f t x w - free k d t x w| ≤ C * bracket w ^ (-kappa k) * profile k w :=
      (hf.approximation ht x w hT).trans (mul_le_mul_of_nonneg_left
        (envelope_le_profile ..) (mul_nonneg hC (Real.rpow_nonneg (bracket_pos _).le _)))
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine (mul_le_mul_of_nonneg_left ha (speed_nonneg k _)).trans ?_
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (correction_weight_bound k hv w) hC)
  · rw [integral_const_mul, he]
    unfold C correctionConstant
    ring

end BoltzmannSoft
