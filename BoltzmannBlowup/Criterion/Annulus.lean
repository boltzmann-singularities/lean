module

public import BoltzmannBlowup.Singularity.Rate
public import BoltzmannBlowup.Data.Analytic

/-!
# Uniform lower bound on a velocity annulus

In §2.9 (`sec:schwartz`), the proof of `eq:truncation` (1.6) integrates
the lower profile over 2 ≤ |w| ≤ R. The radial comparison used in
§2.6 gives `profile_annulus_lower_exact`. The simpler asymptotic bound
`profile_annulus_lower` has both coefficient and threshold independent
of the potential.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace BoltzmannBlowup

/-- The weighted profile has a genuine integral on every bounded annulus. -/
theorem profile_annulus_integrable (k : Kernel) (R : ℝ) :
    IntegrableOn (fun w : Vel => speed k w * profile k w) {w | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
  have hs : Continuous (speed k) :=
    (Real.continuous_rpow_const k.nonneg).comp continuous_norm
  have hc := hs.mul (profile_contDiff k).continuous
  refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vel) R)).mono_set ?_
  intro w hw
  simpa only [Metric.mem_closedBall, dist_zero_right] using hw.2

/-- The Jacobian in polar coordinates cancels the inverse square in
the radial minorant from `origin_mass_lower`. -/
private theorem annulus_radial {R : ℝ} (hR : 2 ≤ R) :
    (∫ w : Vel in {w | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R}, originMass ‖w‖ / ‖w‖ ^ 2) =
      4 * π * ∫ r in (2 : ℝ)..R, originMass r := by
  let S := {w : Vel | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  let G := (Icc (2 : ℝ) R).indicator fun r => originMass r / r ^ 2
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
    ring
  have he : EqOn (fun r : ℝ => r ^ 2 * G r)
      ((Icc (2 : ℝ) R).indicator originMass) (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    by_cases hm : r ∈ Icc (2 : ℝ) R
    · simp only [G, indicator_of_mem hm]
      field_simp
    simp only [G, indicator_of_notMem hm, mul_zero]
  have hsub : Icc (2 : ℝ) R ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h.1
  rw [← integral_indicator hS]
  change (∫ w : Vel, G ‖w‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure Vel) G, hd, hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hR]
  push_cast
  ring

/-- Lower bound with the full endpoint correction for every radius at least two. -/
theorem profile_annulus_lower_exact (k : Kernel) {R : ℝ} (hR : 2 ≤ R) :
    π / 12 * (log R ^ (1 / 10 : ℝ) / (1 / 10) - log 2 ^ (1 / 10 : ℝ) / (1 / 10)) ≤
      ∫ w : Vel in {w | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R}, speed k w * profile k w := by
  have hn (w : Vel) (hw : w ∈ {z : Vel | 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
      0 ≤ originMass ‖w‖ / ‖w‖ ^ 2 := by
    have hl : 0 < log ‖w‖ := log_pos (lt_of_lt_of_le (by norm_num) hw.1)
    unfold originMass
    positivity
  have h := setIntegral_mono_of_nonneg hn (fun w hw => origin_mass_lower k hw.1)
    ((profile_annulus_integrable k R).integrable.const_mul 48)
  rw [annulus_radial hR, origin_mass_integral hR, integral_const_mul] at h
  linarith only [h]

/-- The logarithmic growth used in `eq:truncation` is uniform in γ. -/
theorem profile_annulus_lower :
    ∀ᶠ R : ℝ in atTop, ∀ k : Kernel, π / 12 * log R ^ (1 / 10 : ℝ) ≤
      ∫ w : Vel in {w | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R}, speed k w * profile k w := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 2,
    h.eventually (eventually_ge_atTop (2 * log 2 ^ (1 / 10 : ℝ)))] with R hR hl
  intro k
  refine le_trans ?_ (profile_annulus_lower_exact k hR)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 2 * log 2 ^ (1 / 10 : ℝ) ≤ log R ^ (1 / 10 : ℝ) at hl
  have hp : 0 < log 2 ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (log_pos (by norm_num)) _
  linarith only [hl, hp]

end BoltzmannBlowup
