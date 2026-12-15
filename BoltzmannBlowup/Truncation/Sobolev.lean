module

public import BoltzmannBlowup.Truncation.Datum
public import BoltzmannBlowup.Truncation.Initial
public import BoltzmannBlowup.Truncation.Multiplier

/-!
# The uniform Sobolev bound in Remark 3

This is the first estimate of (1.6), `eq:truncation` in `rem:schwartz`.
As in §2.9 (`sec:schwartz`), apply the velocity multiplier to the
original datum. Both operator norm and initial norm estimates use
numerical constants for all γ in the prescribed interval.

Main declarations `truncatedDatum_phase_sobolev` and
`truncatedDatum_phase_bound`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup

/-- The exact critical phase Sobolev class and multiplier bound for g_R. -/
theorem truncatedDatum_phase_sobolev (k : Kernel) (d : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    IntegrablePhaseSobolev (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ∧
      phaseSobolevNorm (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ≤
        Real.sqrt gaussianAverageCost *
          phaseSobolevNorm (sobolevIndex k) (fun z => datum k d z.1 z.2) := by
  have hs := sobolev_index_bounds k
  exact (datum_phase_sobolev k d).velocity_gaussian (by linarith only [hs.1]) hs.2 hR

/-- Remark 3, (1.6). The full phase norm is O(d) with one positive numerical
constant for all 0 ≤ γ ≤ 1, all nonnegative amplitudes and all R ≥ 2. -/
theorem truncatedDatum_phase_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Kernel) (d R : ℝ), 0 ≤ d → 2 ≤ R →
      IntegrablePhaseSobolev (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ∧
        phaseSobolevNorm (sobolevIndex k) (fun z => truncatedDatum k d R z.1 z.2) ≤ C * d := by
  obtain ⟨C, hC, hc⟩ := datum_phase_norm_uniform
  refine ⟨1 + Real.sqrt gaussianAverageCost * C, by positivity, fun k d R hd hR => ?_⟩
  obtain ⟨hi, hb⟩ := truncatedDatum_phase_sobolev k d hR
  refine ⟨hi, hb.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (hc k d) (Real.sqrt_nonneg gaussianAverageCost)
  rw [abs_of_nonneg hd, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd)

end BoltzmannBlowup
