module

public import BoltzmannBlowup.Fluid.Spectral.PairNorm
public import BoltzmannBlowup.Fluid.Spectral.Transport
public import BoltzmannBlowup.Fluid.LerayEntropy.DynamicCut
public import BoltzmannBlowup.Fluid.LerayEntropy.DynamicBound

/-!
# Weighted errors from the velocity cutoff

In Remark 4 after `sec:conclude`, the cutoff equals one until the
velocity norm reaches the inverse fourth root of the Knudsen number.
The estimates `cut_norm` and `missed_norm` allow an arbitrary test
with temperate growth. The latter error gains two powers of ε at the
expense of the eighth velocity moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy.Dynamic
open Expansion (memLp_sqrtM_mul)

variable {W g : Vel → ℝ} {ε : ℝ}

/-- A velocity polynomial with eight further powers. -/
def eighth (W : Vel → ℝ) (v : Vel) := ‖v‖ ^ 8 * W v

/-- The eighth moment preserves temperate growth. -/
theorem eighth_growth (hw : Function.HasTemperateGrowth W) :
    Function.HasTemperateGrowth (eighth W) := by
  unfold eighth
  simp only [show 8 = 2 * 4 from rfl,pow_mul]
  exact ((Function.hasTemperateGrowth_norm_sq Vel).pow 4).mul hw

/-- A multiplier retained by the cutoff. -/
def cut (ε : ℝ) (g : Vel → ℝ) (v : Vel) := cutoff ε v * g v

/-- The signed error of the cutoff on a weighted multiplier. -/
def missed (ε : ℝ) (W g : Vel → ℝ) (v : Vel) := (cutoff ε v - 1) * (W v * g v)

/-- Truncation contracts the L² norm. -/
theorem cut_norm (ε : ℝ) (hg : MemLp g 2 volume) :
    MemLp (cut ε g) 2 volume ∧ size volume (cut ε g) ≤ size volume g := by
  rw [← one_mul (size volume g)]
  refine size_mono zero_le_one hg
    ((cutoff_smooth ε).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  rw [cut,abs_mul,abs_of_nonneg (cutoff_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (cutoff_le _ _) (abs_nonneg _)

/-- The signed truncation error is at most ε² times a higher weighted norm. -/
theorem missed_norm (hε : 0 ≤ ε) (hw : Function.HasTemperateGrowth W)
    (hg : Measurable g) (hi : MemLp (fun v => eighth W v * g v) 2 volume) :
    MemLp (missed ε W g) 2 volume ∧
      size volume (missed ε W g) ≤ ε ^ 2 * size volume (fun v => eighth W v * g v) := by
  have hm : Measurable (missed ε W g) :=
    ((cutoff_smooth ε).continuous.measurable.sub_const _).mul
      (hw.1.continuous.measurable.mul hg)
  refine size_mono (sq_nonneg _) hi hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [missed,abs_mul,abs_sub_comm,eighth,mul_assoc (‖v‖ ^ 8),abs_mul (‖v‖ ^ 8),
    abs_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 8),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cutoff_error hε v) (abs_nonneg _)

/-- Weighted Maxwellian test in L². -/
theorem gaussian_mem (hw : Function.HasTemperateGrowth W) :
    MemLp (fun v => W v * sqrtM v) 2 volume := by
  simpa only [mul_comm (sqrtM _)] using memLp_sqrtM_mul hw

/-- Absolute convergence and bound for the quadratic projected moment. -/
theorem quadratic_bound (hw : Function.HasTemperateGrowth W) {H : Vel → ℝ}
    (hh : MemLp H 2 volume) :
    Integrable (fun v => W v * P H v ^ 2) ∧
      |quadraticMoment W H| ≤ profileNorm W * size volume H ^ 2 := by
  have he (v) : W v * P H v ^ 2 = W v * P H v * P H v := by ring
  simp only [quadraticMoment,he]
  refine ⟨(projection_mem hw H).integrable_mul (P_memLp H),
    (pair_le (projection_mem hw H) (P_memLp H)).trans ?_⟩
  rw [sq,← mul_assoc]
  exact mul_le_mul (projection_le hw hh) (Real.sqrt_le_sqrt (P_contraction hh))
    (size_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg ..))

end BoltzmannBlowup.Fluid.Spectral
