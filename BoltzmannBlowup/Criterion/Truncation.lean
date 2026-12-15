module

public import BoltzmannBlowup.Criterion.Annulus
public import BoltzmannBlowup.Criterion.Frequency
public import BoltzmannBlowup.Singularity.Density
public import BoltzmannBlowup.Truncation.Limit

/-!
# Frequency for the Gaussian truncations

In §2.9 (`sec:schwartz`), the proof of `eq:truncation` (1.6) first
estimates the frequency at time one. `truncated_supMoment_lt_top`
makes explicit the finiteness needed to apply (1.5) for each fixed R.
`truncated_solution_focus_lower` and `truncated_frequency_annulus`
give the lower bounds with constants independent of R, γ and ε.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace BoltzmannBlowup

variable {d R : ℝ}

/-- The Gaussian cutoff supplies two extra velocity powers for each fixed R. -/
theorem truncatedDatum_extra_power (k : Kernel) (hd : 0 ≤ d) (hR : 0 < R) (x v : Vel) :
    truncatedDatum k d R x v ≤ d * R ^ 2 / bracket v ^ (degree k + 2) := by
  have hV := bracket_pos v
  have hcut : exp (-(bracket v ^ 2) / R ^ 2) ≤ R ^ 2 / bracket v ^ 2 := by
    rw [neg_div, exp_neg]
    have h : 0 < bracket v ^ 2 / R ^ 2 := by positivity
    simpa only [inv_div] using inv_anti₀ h
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hdata : datum k d x v ≤ d * (1 / bracket v ^ degree k) :=
    ((datum_spatial_max k hd v).2 ⟨x, rfl⟩).trans
      (mul_le_mul_of_nonneg_left (hard_profile_le k v) hd)
  have hn : 0 ≤ datum k d x v :=
    mul_nonneg (mul_nonneg hd (profile_pos _ _).le) (exp_pos _).le
  refine (mul_le_mul hcut hdata hn (by positivity)).trans_eq ?_
  rw [Real.rpow_add hV, Real.rpow_two]
  ring

/-- In particular the initial moment for (1.6) is finite at every positive radius. -/
theorem truncated_supMoment_lt_top (k : Kernel) (hd : 0 ≤ d) (hR : 0 < R) :
    supMoment k (spaceSup (truncatedDatum k d R)) < ⊤ :=
  supMoment_lt_top_of_extra_power k (by norm_num : (0 : ℝ) < 2)
    (mul_nonneg hd (sq_nonneg _)) (truncatedDatum_extra_power k hd hR)

/-- At time one the lower barrier on the ball |v| ≤ R retains a uniform
fraction of the critical profile in (1.2). -/
theorem truncated_solution_focus_lower (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hR : 2 ≤ R) {v : Vel} (hv : ‖v‖ ≤ R) :
    barrierFactor * exp (-2) * d * profile k v ≤
      solutionFor k (truncatedDatum k d R) 1 0 v := by
  have hg := admissible_truncatedDatum k hd R
  have hl := ((hg.solution hd hs).bounds hg zero_le_one 0 v).1
  rw [one_smul, zero_sub] at hl
  refine le_trans ?_ hl
  rw [mul_assoc _ d, mul_assoc]
  have hb : barrierFactor ≤ exp (-(SmallData.lineConstant * (2 * d))) := by
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num [SmallData.lineConstant])))
  exact mul_le_mul hb (truncatedDatum_focus_lower k hd.le hR hv)
    (mul_nonneg (exp_pos _).le (mul_nonneg hd.le (profile_pos k v).le)) (exp_pos _).le

/-- The stationary velocity provides a positive factor uniformly in the
cutoff and potential for the loss term in (1.6). -/
theorem truncated_solution_origin_lower (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hR : 2 ≤ R) :
    barrierFactor * exp (-2) * d * profile .constant 0 ≤
      solutionFor k (truncatedDatum k d R) 1 0 0 := by
  simpa only [profile, bracket, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sqrt_one,
    one_rpow] using truncated_solution_focus_lower k hd hs hR (v := 0)
      (by rw [norm_zero]; linarith only [hR])

/-- Restriction of the genuine frequency integral to 2 ≤ |v| ≤ R as
in the last paragraph of `sec:schwartz`. -/
theorem truncated_frequency_annulus (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hR : 2 ≤ R)
    (hi : Integrable (fun v => speed k v * solutionFor k (truncatedDatum k d R) 1 0 v)) :
    barrierFactor * exp (-2) * d *
        (∫ v : Vel in {v | 2 ≤ ‖v‖ ∧ ‖v‖ ≤ R}, speed k v * profile k v) ≤
      frequency k (solutionFor k (truncatedDatum k d R)) 1 := by
  have hf := (admissible_truncatedDatum k hd R).solution hd hs
  have hn (v : Vel) :=
    mul_nonneg (speed_nonneg k v) (hf.1.nonneg 1 0 v)
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := {v : Vel | 2 ≤ ‖v‖ ∧ ‖v‖ ≤ R}) hi
    (ae_of_all _ hn))
  refine setIntegral_mono_of_nonneg ?_ ?_ hi.integrableOn
  · intro v _
    exact mul_nonneg (mul_nonneg (mul_nonneg barrier_factor_pos.le (exp_pos _).le) hd.le)
      (mul_nonneg (speed_nonneg _ _) (profile_pos _ _).le)
  · intro v hv
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (truncated_solution_focus_lower k hd hs hR hv.2)
      (speed_nonneg _ _)

end BoltzmannBlowup
