module

public import BoltzmannBlowup.Fluid.LerayMicro.MixedCost
public import BoltzmannBlowup.Fluid.LerayMicro.Fibre
public import BoltzmannBlowup.Fluid.LerayEntropy.DynamicCut
public import BoltzmannBlowup.Fluid.Spectral.Rate

/-!
# Square bounds for the six terms of the defect

In Remark 4 (`sec:conclude`), subtract the two collision invariants
from the source before estimating. The remaining factors separate in
the incoming velocities. Here we estimate the factors depending on the
first velocity in the Maxwellian tails and the central region.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- Cost of the cutoff error at the first velocity. -/
def tail (W : Vel → ℝ) (v : Vel) := ‖v‖ ^ 16 * W v ^ 2 * M v

/-- Cost of the cutoff error against the polynomial modes. -/
def tailModes (W : Vel → ℝ) (v : Vel) := ‖v‖ ^ 16 * W v ^ 2 * modes v

/-- Error of the linearised first source factor in velocity. -/
def remainder (W : Vel → ℝ) (ε : ℝ) (F : Gas) (z : ST) (v : Vel) :=
  W v * difference observable 1 ε F z.1 z.2 v

/-- Weight lost by imposing the velocity cutoff. -/
def lost (W : Vel → ℝ) (ε : ℝ) (v : Vel) := (cutoff ε v - 1) * W v

variable {W H : Vel → ℝ} {ε K : ℝ} {F : Gas} {z : ST}

/-- The polynomial factor in both cutoff costs has temperate growth. -/
theorem tail_growth (hw : Function.HasTemperateGrowth W) :
    Function.HasTemperateGrowth (fun v => ‖v‖^16 * W v^2) := by
  have hn : Function.HasTemperateGrowth (fun v : Vel => ‖v‖ ^ 16) := by
    simpa only [Pi.pow_def,← pow_mul] using!
      (Function.hasTemperateGrowth_norm_sq Vel).pow 8
  exact hn.mul (hw.pow 2)

/-- Integrability of the cutoff cost including all macroscopic modes. -/
theorem tailModes_int (hw : Function.HasTemperateGrowth W) : Integrable (tailModes W) := by
  refine (integrable_mul_M ((tail_growth hw).mul shape_growth)).congr (ae_of_all _ fun v => ?_)
  simp only [tailModes,modes_eq,Pi.mul_apply,mul_assoc]

/-- Multiplying by the cutoff never increases a squared norm. -/
theorem cutoff_contraction (h : SquareBound volume H K) (ε : ℝ) :
    SquareBound volume (fun v => cutoff ε v * H v) K := by
  refine SquareBound.of_le (((cutoff_smooth ε).continuous.measurable).mul h.meas) h.int
    (ae_of_all _ fun v => ?_) h.le
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (cutoff_nonneg _ _) (cutoff_le _ _))

/-- The lost invariant has a fourth-power cost in ε when squared. -/
theorem lost_sq (hε : 0 < ε) (W : Vel → ℝ) (v : Vel) :
    lost W ε v ^ 2 ≤ ε^4 * (‖v‖^16 * W v^2) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (cutoff_error hε.le v) 2
  rw [sq_abs,sub_sq_comm] at he
  rw [lost,mul_pow]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)

/-- The lost invariant multiplying a Maxwellian square root. -/
theorem lost_root (hw : Function.HasTemperateGrowth W) (hε : 0 < ε) :
    SquareBound volume (fun v => lost W ε v * sqrtM v) (ε^4 * ∫ v, tail W v) := by
  have hm : Measurable (lost W ε) :=
    (((cutoff_smooth ε).continuous.measurable).sub measurable_const).mul hw.1.continuous.measurable
  have hi : Integrable (tail W) := integrable_mul_M (tail_growth hw)
  refine SquareBound.of_le (hm.mul continuous_sqrtM.measurable) (hi.const_mul (ε^4))
    (ae_of_all _ fun v => ?_) (integral_const_mul ..).le
  rw [mul_pow,sqrtM_sq]
  exact (mul_le_mul_of_nonneg_right (lost_sq hε W v) (M_pos v).le).trans_eq (by
    unfold tail
    ring)

/-- The lost invariant multiplying the projected fluctuation. -/
theorem lost_projection (hw : Function.HasTemperateGrowth W) (hε : 0 < ε)
    (hh : MemLp H 2 volume) :
    SquareBound volume (fun v => lost W ε v * Spectral.P H v)
      ((ε^4 * ∫ v, tailModes W v) * ∫ v, H v^2) := by
  have hm : Measurable (lost W ε) :=
    (((cutoff_smooth ε).continuous.measurable).sub measurable_const).mul hw.1.continuous.measurable
  have hn : 0 ≤ (∫ v, H v^2) := integral_nonneg fun _ => sq_nonneg _
  have hi := ((tailModes_int hw).const_mul (ε^4)).mul_const (∫ v, H v^2)
  refine SquareBound.of_le (hm.mul (Spectral.P_continuous H).measurable)
    hi (ae_of_all _ fun v => ?_) ?_
  · rw [mul_pow]
    exact (mul_le_mul (lost_sq hε W v) (Spectral.P_pointwise hh v)
      (sq_nonneg _) (by positivity)).trans_eq (by
        change _ * (_ * modes v) = _
        unfold tailModes
        ring)
  · rw [integral_mul_const,integral_const_mul]

/-- The truncated invariant multiplying the unexpanded first factor. -/
theorem cut_first (hw : Function.HasTemperateGrowth W)
    (h : Leading.Fiber ε F z.1 z.2)
    (hd : ∀ s ≥ 0, observable s ^ 2 ≤ K * min 1 ((Real.sqrt s - 1)^2)) :
    SquareBound volume (fun v => cutoff ε v * (ε * W v * first ε F z.1 z.2 v))
      (K * ∫ v, mix W ε (fluct ε F) z v) := by
  have hm : Measurable (fluct ε F z.1 z.2) :=
    (h.meas.sqrt.sub continuous_sqrtM.measurable).div_const _
  have hn : Measurable (first ε F z.1 z.2) :=
    (continuous_sqrtM.measurable.mul
      (linearised.meas.comp (h.meas.div continuous_M.measurable))).div_const _
  refine cutoff_contraction (SquareBound.of_le
    ((hw.1.continuous.measurable.const_mul _).mul hn)
    ((mix_int (H := fluct ε F) (z := z) hw hm ε).const_mul K) ?_
    (integral_const_mul ..).le) ε
  filter_upwards [h.nonneg] with v hv
  have he := first_scaled h.pos hd (F := F) (p := (z,v)) hv
  unfold mix weight
  simp only [field,Pi.mul_apply] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (W v))]

end BoltzmannBlowup.Fluid.LerayMicro.Source
