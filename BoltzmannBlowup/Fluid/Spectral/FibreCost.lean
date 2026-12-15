module

public import BoltzmannBlowup.Fluid.Spectral.MomentError

/-!
# A velocity-fibre estimate for the flux remainder

For Remark 4 after `sec:conclude`, `moment_error_le` bounds all
four remainder terms by `localError`. Only the square of the
fluctuation and the collision production enter `localBudget`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging (ST)
open LerayEntropy (fluct rate)
open Energy (collisionVolume)

variable {ε : ℝ} {W : Vel → ℝ} {F : Gas} {z : ST}

/-- A locally integrable budget combining entropy and production. -/
def localBudget (ε : ℝ) (F : Gas) (z : ST) :=
  1 + size volume (fluct ε F z.1 z.2) ^ 2 + size collisionVolume (rate ε F z.1 z.2) ^ 2

/-- Cost common to the four errors of a weighted moment. -/
def localError (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) :=
  let H := fluct ε F z.1 z.2
  (ε + ε ^ 2) * (1 + size volume H ^ 2) +
    size volume H * size volume (H - P H) +
    size volume H * size volume (deviation W ε F z)

/-- The budget is nonnegative. -/
theorem localBudget_nonneg (ε : ℝ) (F : Gas) (z : ST) : 0 ≤ localBudget ε F z :=
  add_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _)

/-- The error majorant is nonnegative. -/
theorem localError_nonneg (W : Vel → ℝ) (hε : 0 ≤ ε) (F : Gas) (z : ST) :
    0 ≤ localError W ε F z :=
  add_nonneg (add_nonneg (mul_nonneg (add_nonneg hε (sq_nonneg _))
    (add_nonneg zero_le_one (sq_nonneg _))) (mul_nonneg (size_nonneg ..) (size_nonneg ..)))
      (mul_nonneg (size_nonneg ..) (size_nonneg ..))

/-- The microscopic part of the error budget. -/
theorem microscopic_cost (W : Vel → ℝ) (hε : 0 ≤ ε) (F : Gas) (z : ST) :
    let H := fluct ε F z.1 z.2
    size volume H * size volume (H - P H) ≤ localError W ε F z :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_left (mul_nonneg
    (add_nonneg hε (sq_nonneg _)) (add_nonneg zero_le_one (sq_nonneg _))))
    (mul_nonneg (size_nonneg ..) (size_nonneg ..))

private theorem cutoff_cost (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) :
    let H := fluct ε F z.1 z.2
    (ε + ε ^ 2) * (1 + size volume H ^ 2) ≤ localError W ε F z :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (size_nonneg ..) (size_nonneg ..)))
    (mul_nonneg (size_nonneg ..) (size_nonneg ..))

private theorem deviation_cost (W : Vel → ℝ) (hε : 0 ≤ ε) (F : Gas) (z : ST) :
    size volume (fluct ε F z.1 z.2) * size volume (deviation W ε F z) ≤
      localError W ε F z :=
  le_add_of_nonneg_left (add_nonneg (mul_nonneg (add_nonneg hε (sq_nonneg _))
    (add_nonneg zero_le_one (sq_nonneg _))) (mul_nonneg (size_nonneg ..) (size_nonneg ..)))

/-- A finite constant depending only on the polynomial test. -/
def momentConstant (W : Vel → ℝ) :=
  2 * size volume (fun v => eighth W v * sqrtM v) +
    profileNorm (eighth W) + 1 + profileNorm W

/-- Positivity of the moment constant. -/
theorem momentConstant_pos (W : Vel → ℝ) : 0 < momentConstant W := by
  unfold momentConstant profileNorm size
  positivity

/-- Pointwise estimate of the error of a polynomial moment of the
renormalised density. -/
theorem moment_error_le (hw : Function.HasTemperateGrowth W)
    (h : LerayEntropy.Leading.Fiber ε F z.1 z.2) :
    |momentError W ε F z| ≤ momentConstant W * localError W ε F z := by
  let H := fluct ε F z.1 z.2
  let D := localError W ε F z
  have hε := h.pos
  have hi : MemLp H 2 volume := h.phase
  have hn := size_nonneg volume H
  have h₀ : 0 ≤ profileNorm W := Real.sqrt_nonneg _
  have h₁ : 0 ≤ profileNorm (eighth W) := Real.sqrt_nonneg _
  have ht : (ε + ε ^ 2) * (1 + size volume H ^ 2) ≤ D := cutoff_cost W ε F z
  have hu : ε * size volume H ≤ D :=
    (mul_le_mul (le_add_of_nonneg_right (sq_nonneg ε))
      (show size volume H ≤ 1 + size volume H ^ 2 by nlinarith only [sq_nonneg (size volume H - 1)])
      hn (by positivity)).trans ht
  have hv : ε ^ 2 * size volume H ^ 2 ≤ D :=
    (mul_le_mul (le_add_of_nonneg_left hε.le) (le_add_of_nonneg_left zero_le_one)
      (sq_nonneg _) (by positivity)).trans ht
  let G (v) := eighth W v * sqrtM v
  have ha : |(2/ε) * product H (missed ε W sqrtM)| ≤ 2 * size volume G * D := by
    have hx := missed_norm hε.le hw continuous_sqrtM.measurable (gaussian_mem (eighth_growth hw))
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2/ε)]
    calc
      _ ≤ (2/ε) * (size volume H * (ε ^ 2 * size volume G)) :=
        mul_le_mul_of_nonneg_left ((pair_le hi hx.1).trans
          (mul_le_mul_of_nonneg_left hx.2 hn)) (by positivity)
      _ = 2 * size volume G * (ε * size volume H) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (size_nonneg ..))
  have hb : |product H (missed ε W (P H))| ≤ profileNorm (eighth W) * D := by
    have hx := missed_norm hε.le hw (P_continuous H).measurable
      (projection_mem (eighth_growth hw) H)
    calc
      _ ≤ size volume H * (ε ^ 2 * (profileNorm (eighth W) * size volume H)) :=
        (pair_le hi hx.1).trans (mul_le_mul_of_nonneg_left
          (hx.2.trans (mul_le_mul_of_nonneg_left (projection_le (eighth_growth hw) hi)
            (sq_nonneg _))) hn)
      _ = profileNorm (eighth W) * (ε ^ 2 * size volume H ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv h₁
  have hc : |product H (cut ε (deviation W ε F z))| ≤ D := by
    have hx := cut_norm ε (deviation_mem hw h)
    exact (pair_le hi hx.1).trans ((mul_le_mul_of_nonneg_left hx.2 hn).trans
      (deviation_cost W hε.le F z))
  have hd : |product (H - P H) (fun v => W v * P H v)| ≤ profileNorm W * D := by
    calc
      _ ≤ size volume (H - P H) * (profileNorm W * size volume H) :=
        (pair_le (hi.sub (P_memLp H)) (projection_mem hw H)).trans
          (mul_le_mul_of_nonneg_left (projection_le hw hi) (size_nonneg ..))
      _ = profileNorm W * (size volume H * size volume (H - P H)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (microscopic_cost W hε.le F z) h₀
  rw [four_errors hw h,momentConstant,add_mul,add_mul,add_mul,one_mul]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add ha hb)) hc)) hd)

end BoltzmannBlowup.Fluid.Spectral
