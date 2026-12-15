module

public import BoltzmannBlowup.Mild.FiniteMoment
public import BoltzmannBlowup.Criterion.Consequences
public import BoltzmannBlowup.Truncation.Sobolev

/-!
# Quantitative loss at the centre for the truncated solutions

The last paragraph of §2.9 (`sec:schwartz`) applies the frequency lower
bound and the pointwise gain estimate at time one. We first verify
`truncated_derivative` from the finite moment, then prove both estimates
in (1.6), `eq:truncation`, with constants and cutoff independent of the
potential and the admissible positive amplitude in `truncation_estimate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Topology

namespace BoltzmannBlowup

variable {d R : ℝ}

/-- The time derivative in (1.6) exists and equals the gain minus the loss. -/
theorem truncated_derivative (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hR : 0 < R) :
    let f := solutionFor k (truncatedDatum k d R)
    HasDerivAt (fun t => f t 0 0) (gain k f f 1 0 0 - f 1 0 0 * frequency k f 1) 1 := by
  have ha := admissible_truncatedDatum k hd R
  have hf := ha.solution hd hs
  exact hf.deriv_origin_of_moment (hf.continuousOn ha hd hs)
    (truncated_future_supMoment_lt_top k hd hs hR)

/-- The time derivative at the centre is negative with magnitude at least
a fixed multiple of d² (log R)^(1−q) for all sufficiently large cutoffs. -/
theorem truncated_derivative_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ (k : Kernel) {d : ℝ}, 0 < d →
      d ≤ SmallData.threshold → c * d ^ 2 * log R ^ (1 / 10 : ℝ) ≤
        -deriv (fun t => solutionFor k (truncatedDatum k d R) t 0 0) 1 := by
  let A : ℝ := barrierFactor * exp (-2) * profile .constant 0
  let B : ℝ := barrierFactor * exp (-2) * (π / 12)
  let C : ℝ := 4 * (12 * bracket 0 * ∫ w : Vel, 1 / bracket w ^ 4)
  have hA : 0 < A := mul_pos (mul_pos barrier_factor_pos (exp_pos _)) (profile_pos _ _)
  have hB : 0 < B := mul_pos (mul_pos barrier_factor_pos (exp_pos _)) (by positivity)
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop
  refine ⟨A * B / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, truncated_frequency_lower,
    (hL.const_mul_atTop (show 0 < A * B / 2 by positivity)).eventually
      (eventually_ge_atTop C)] with R hR hν hlarge
  intro k d hd hs
  let f := solutionFor k (truncatedDatum k d R)
  have hp : 0 < R := by linarith only [hR]
  have h₀ : A * d ≤ f 1 0 0 := by
    simpa only [A, mul_right_comm _ d (profile .constant 0)] using
      truncated_solution_origin_lower k hd hs hR
  have hf : GasBall k (2 * d) f := ((admissible_truncatedDatum k hd R).solution hd hs).1
  have hgain : gain k f f 1 0 0 ≤ C * d ^ 2 :=
    (hf.gain_bound 1 0 0).trans_eq (by unfold C; ring)
  have hnonneg : 0 ≤ log R := log_nonneg (by linarith only [hR])
  have hloss := mul_le_mul h₀ (hν k hd hs)
    (show 0 ≤ B * d * log R ^ (1 / 10 : ℝ) by positivity) (hf.nonneg _ _ _)
  change C ≤ A * B / 2 * log R ^ (1 / 10 : ℝ) at hlarge
  change A * d * (B * d * log R ^ (1 / 10 : ℝ)) ≤ f 1 0 0 * frequency k f 1 at hloss
  rw [(truncated_derivative k hd hs hp).deriv]
  change _ ≤ -(gain k f f 1 0 0 - f 1 0 0 * frequency k f 1)
  linarith only [hloss, hgain, mul_le_mul_of_nonneg_right hlarge (sq_nonneg d)]

/-- Both estimates of (1.6), with uniform positive constants. -/
theorem truncation_estimate :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ SmallData.threshold →
        IntegrablePhaseSobolev (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ∧
        phaseSobolevNorm (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ≤ C * d ∧
        c * d ^ 2 * log R ^ (1 / 10 : ℝ) ≤
          -deriv (fun t => solutionFor k (truncatedDatum k d R) t 0 0) 1 := by
  obtain ⟨C,hC,hb⟩ := truncatedDatum_phase_bound
  obtain ⟨c,hc,hl⟩ := truncated_derivative_lower
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [eventually_ge_atTop 2,hl] with R hR h
  intro k d hd hs
  exact ⟨(hb k d R hd.le hR).1,(hb k d R hd.le hR).2,h k hd hs⟩

end BoltzmannBlowup
