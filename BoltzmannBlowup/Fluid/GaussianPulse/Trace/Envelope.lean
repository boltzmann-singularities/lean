module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Bounds

/-!
# A two-window envelope for the physical shell moments

Section 3, `eq:pulse`. The first change of power extracts the axial
decay τ⁻²⁴. The second uses the Gaussian decay at the physical distance
travelled to sum moments of arbitrarily high order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

/-- Shift a shell estimate to the time-scaled moment. -/
theorem shift_upper {a g x y : ℝ} {k : ℕ}
    (h : ratio a τ n^k * x ≤ y * sc n g) :
    τ^k * x ≤ y * sc n (g-a*k) := by
  rw [ratio,mul_pow,sc_pow,mul_right_comm,← le_div_iff₀ (sc_pos _ _),mul_div_assoc,sc_div] at h
  exact h

/-- Shift a shell estimate from below to the time-scaled moment. -/
theorem shift_lower {a g x y : ℝ} {k : ℕ}
    (h : y * sc n g ≤ ratio a τ n^k * x) :
    y * sc n (g-a*k) ≤ τ^k * x := by
  rw [ratio,mul_pow,sc_pow,mul_right_comm _ (sc n _),← div_le_iff₀ (sc_pos _ _),
    mul_div_assoc,sc_div] at h
  exact h

/-- Physical central moments of the paper's Gaussian shells obey the
two-scale envelope for every nonnegative real moment order. -/
theorem envelope (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T : ℝ) :
    ∃ c C, Envelope (terms ε T S d m) N (growth d m) c C := by
  obtain ⟨A,hA,hu⟩ := scaled_upper hN hε hm T
  obtain ⟨c,hc,hl⟩ := scaled_lower hN hε hm T
  refine ⟨c,A * 2^24,hc,by positivity,?_,?_,?_,?_,?_,?_⟩
  · intro τ _ n hn
    rw [← integral_sample hε]
    exact integral_nonneg (sample_nonneg hN hε hn T m τ)
  · intro τ _ n hn
    simpa only [one_mul] using hu hn (τ := τ) zero_le_one
      (show (0:ℝ) ≤ 2^24 by positivity) (fun w => by
        rw [one_mul]
        exact (center_le_one _ _ _).trans (by norm_num))
  · intro τ hτ n hn h
    simpa only [one_mul] using hl hn (τ := τ) zero_le_one (fun w hw => by
      rw [one_mul]
      exact center_short ⟨(ratio_pos _ hτ n).le,h⟩
        ⟨(ratio_pos _ hτ n).le,(ratio_le hτ n).trans h⟩ hw)
  · intro τ hτ n hn
    have ha := (ratio_pos axialPower hτ n).le
    have h := hu hn (τ := τ) (pow_nonneg ha 24)
      (show (0:ℝ) ≤ 2^24 by positivity) (fun w =>
        (center_axial ha _ w).trans (mul_le_of_le_one_right
          (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))))
    simpa only [residual,Nat.cast_ofNat] using shift_upper h
  · intro τ hτ n hn ha hg
    have h := hl hn (τ := τ) (pow_nonneg (ratio_pos axialPower hτ n).le 24)
      (fun _ hw => center_long ha ⟨(ratio_pos _ hτ n).le,hg⟩ hw)
    simpa only [residual,Nat.cast_ofNat] using shift_lower h
  · intro k
    have hk := gaussianCost_pos k
    refine ⟨A * (2^24 * gaussianCost k),by positivity,?_⟩
    intro τ hτ n hn
    have ha := (ratio_pos axialPower hτ n).le
    have hg := (ratio_pos velocityPower hτ n).le
    have h := hu hn (τ := τ) (mul_nonneg (pow_nonneg ha 24) (pow_nonneg hg (2*k)))
      (show (0:ℝ) ≤ 2^24 * gaussianCost k by positivity) (fun w => by
        rw [mul_assoc,mul_left_comm]
        exact center_far ha hg w k)
    rw [mul_assoc] at h
    have h' := shift_upper h
    rw [mul_left_comm] at h'
    simpa only [residual,Nat.cast_ofNat,Nat.cast_mul] using shift_upper h'

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
