module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Integral
public import BoltzmannBlowup.Fluid.Pulse.CurrentRate

/-!
# Positive current estimate for the Gaussian pulse

Section 3.3 (`eq:free`), including the two displayed estimates for
the positive population. The pure width estimate is independent of
the choice of density power. After multiplication by the parabolic
scale the remaining dyadic power is summable for both alternatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

/-- The positive summand of (3.4) gives a smooth representative in X and
obeys the exact inverse square root bound of §3.3 at all flight times. -/
theorem positive_flux : ∃ C > (0:ℝ), ∀ d n s, 0 ≤ s →
    MemX (flux (positivePart d n) s) ∧
    xNorm (flux (positivePart d n) s) ≤
      C * sc n (speedPower - d) * (axialScale n + s * speed n)^(-(1:ℝ)/2) := by
  obtain ⟨C,hC,h⟩ := Paired.average_X
  refine ⟨C/2, by positivity, fun d n s hs => ?_⟩
  obtain ⟨hm,hb⟩ := h n (s * speed n) (mul_nonneg hs (speed_pos n).le)
  rw [Paired.flux_eq]
  refine ⟨hm.smul _, ?_⟩
  have ha := sc_pos n (speedPower - d)
  rw [xNorm_smul _ hm, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ sc n (speedPower - d) / 2)).trans_eq (by ring)

private theorem quarter {K B s : ℝ} (hK : 0 < K) (hB : 0 < B) (hs : 0 ≤ s) :
    s^((1:ℝ)/4) * (B + s*K)^(-(1:ℝ)/2) ≤ (K*B)^(-(1:ℝ)/4) := by
  have hW : 0 < B+s*K := by positivity
  have h : s * (K*B) ≤ (B+s*K)^2 := by
    rw [← mul_assoc, sq]
    exact mul_le_mul (le_add_of_nonneg_left hB.le)
      (le_add_of_nonneg_right (mul_nonneg hs hK.le)) hB.le hW.le
  rw [neg_div, neg_div, Real.rpow_neg hW.le, Real.rpow_neg (mul_nonneg hK.le hB.le),
    ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Real.mul_rpow hs (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]
  norm_num

/-- The second estimate of §3.3, including the parabolic rescaling. -/
theorem scaled_positive_flux : ∃ C > (0:ℝ), ∀ d n s, 0 ≤ s →
    s^((1:ℝ)/4) * xNorm (flux (positivePart d n) s) ≤
      C * sc n (3*speedPower/4 - d - β/4) := by
  obtain ⟨C,hC,h⟩ := positive_flux
  refine ⟨C, hC, fun d n s hs => ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (h d n s hs).2 (Real.rpow_nonneg hs ((1:ℝ)/4))
  have h₂ := mul_le_mul_of_nonneg_left (quarter (speed_pos n) (axialScale_pos n) hs)
    (mul_nonneg hC.le (sc_nonneg n (speedPower - d)))
  refine h₁.trans ?_
  rw [mul_left_comm]
  refine h₂.trans_eq ?_
  rw [speed, axialScale, sc_mul, sc_rpow, mul_assoc, sc_mul]
  congr 2
  ring

/-- The dyadic power in the rescaled estimate is strictly negative. -/
theorem positive_flux_power_neg {d : ℝ} (hd : -(1:ℝ)/256 ≤ d) :
    3*speedPower/4 - d - β/4 < 0 := by
  unfold speedPower β
  linarith

/-- Absolute velocity integrability of the positive current on every flight. -/
theorem positive_flux_integrable (d : ℝ) (n : ℕ) (s : ℝ) (y : Vel) :
    Integrable (fun z : Vel => positivePart d n (y + s • z,z) • z) := by
  have hc := (positivePart_smooth d n).continuous.comp
    (show Continuous (fun z : Vel => (y + s • z,z)) by fun_prop)
  refine (hc.smul continuous_id).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0:Vel) (4 * speed n)) ?_)
  intro z hz
  have he : correction d n (y + s • z,z) = 0 := by
    by_contra h
    exact hz (by rw [Metric.mem_closedBall, dist_zero_right]; exact (correction_support h).2)
  change positivePart d n (y + s • z,z) • z = 0
  rw [positivePart, he, mul_zero, zero_smul]

private theorem short_rate {d s : ℝ} (hd : -(1:ℝ)/256 ≤ d) (n : ℕ) (hs : 0 ≤ s) :
    sc n (speedPower - d) * (axialScale n + s * speed n)^(-(1:ℝ)/2) ≤ rate n := by
  have h := Real.rpow_le_rpow_of_nonpos (axialScale_pos n)
    (le_add_of_nonneg_right (mul_nonneg hs (speed_pos n).le)) (by norm_num : -(1:ℝ)/2 ≤ 0)
  refine (mul_le_mul_of_nonneg_left h (sc_nonneg n (speedPower - d))).trans ?_
  rw [axialScale, sc_rpow, sc_mul, rate]
  exact sc_le _ (by unfold speedPower β γ; linarith only [hd])

/-- Uniform summable majorant for the rescaled positive term. The time
gate tends to zero on each fixed shell. -/
theorem positive_flux_rate : ∃ C > (0:ℝ), ∀ d, -(1:ℝ)/256 ≤ d → ∀ n s, 0 ≤ s →
    MemX (flux (positivePart d n) s) ∧
      s^((1:ℝ)/4) * xNorm (flux (positivePart d n) s) ≤ C * timeGate s * rate n := by
  obtain ⟨C,hC,h⟩ := positive_flux
  obtain ⟨D,hD,k⟩ := scaled_positive_flux
  refine ⟨C+D, by positivity, fun d hd n s hs => ⟨(h d n s hs).1, ?_⟩⟩
  have ht := Real.rpow_nonneg hs ((1:ℝ)/4)
  rw [timeGate]
  rcases le_total (s^((1:ℝ)/4)) 1 with hu | hu
  · rw [min_eq_left hu]
    have hx := (h d n s hs).2
    rw [mul_assoc] at hx
    refine (mul_le_mul_of_nonneg_left hx ht).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) ht)
      (short_rate hd n hs) (by
        have hB := axialScale_pos n
        have hK := speed_pos n
        have hA := sc_pos n (speedPower - d)
        positivity) (by positivity)
  rw [min_eq_right hu, mul_one]
  refine (k d n s hs).trans (mul_le_mul (le_add_of_nonneg_left hC.le)
    ?_ (sc_nonneg _ _) (by positivity))
  exact sc_le _ (by unfold speedPower β γ; linarith only [hd])

end BoltzmannBlowup.Fluid.GaussianPulse
