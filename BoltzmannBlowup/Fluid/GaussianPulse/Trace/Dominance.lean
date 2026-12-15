module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Comparison

/-!
# Domination by the terminal Gaussian velocity slice

For the positive contribution to `eq:pulse`, setting the remaining
time to zero maximizes the normalized central kernel. Comparing at
both times with the full signed shell gives an integrable dominating
function whenever the terminal moment is finite.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T d m τ : ℝ} {n N : ℕ} {S : Packets}

private theorem profile_bound (τ : ℝ) (n : ℕ) (w : Vel) :
    profileAt τ n w ≤ profileAt 0 n w := by
  have he := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sq_nonneg (ratio velocityPower τ n * ‖w‖)))
  have ha : ((1 + (ratio axialPower τ n * ‖w‖)^2)^12)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have h₀ : profileAt 0 n w = ζ ‖w‖ := by simp [profileAt,center,ratio]
  rw [h₀]
  exact mul_le_of_le_one_right (ζ_nonneg _)
    ((mul_le_of_le_one_right (Real.exp_pos _).le ha).trans he)

private theorem sample_bound (hN : Tail.Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T m τ : ℝ) (w : Vel) : sample ε T S d m τ n w ≤ 4 * sample ε T S d m 0 n w := by
  have he : mainTerm ε d m τ n w ≤ mainTerm ε d m 0 n w := by
    have hx := sc_pos n (growth d m)
    exact mul_le_mul_of_nonneg_left (profile_bound τ n w) (by positivity)
  linarith only [he,(sample_compare hN hε hn T m τ w).2,
    (sample_compare hN hε hn T m 0 w).1]

private theorem shell_bound (hN : Tail.Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T m t : ℝ) (v : Vel) :
    weighted m (shell ε T S d n) t v ≤ 4 * weighted m (shell ε T S d n) T v := by
  have hv := velocity_pos hε n
  have h := sample_bound hN hε hn T m (T-t) ((velocity ε n)⁻¹ • v)
  rw [sample,sample,sub_sub_cancel,sub_zero,smul_inv_smul₀ hv.ne',
    mul_left_comm 4] at h
  exact (mul_le_mul_iff_right₀ (pow_pos hv 3)).mp h

/-- The density at the focus controls the central velocity slice at
every time, up to the two fixed losses in the positivity comparison. -/
theorem dominated (hN : Tail.Controls S d N) (hε : 0 < ε) (T m t : ℝ) (v : Vel) :
    weighted m (series ε T S d N) t v ≤ 4 * weighted m (series ε T S d N) T v := by
  have h := (point_summable hN hε T m t v).tsum_le_tsum
    (fun i => shell_bound hN hε (Nat.le_add_right N i) T m t v)
    ((point_summable hN hε T m T v).mul_left 4)
  simpa only [weighted,series,tsum_mul_left] using h

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
