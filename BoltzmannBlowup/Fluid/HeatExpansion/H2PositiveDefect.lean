module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2PositiveClip

/-!
# A continuous nonnegative defect in phase L²

In §2 (`sec:regular`, `eq:approx`) physical nonnegativity is equivalent
to the vanishing of a squared distance on phase L². `defect_min` proves
the projection inequality and `defect_continuous` follows from the
triangle inequality. The time derivative of the projection itself is
not needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

namespace Positive

/-- Scalar phase-space L². -/
abbrev State := Lp ℝ 2 phaseVolume

/-- Pointwise signed error below the physical obstacle. -/
def error (ε : ℝ) (f : Phase → ℝ) (z : Phase) : ℝ := fault ε z.2 (f z)

variable {ε : ℝ}

/-- The squared error is dominated by the fluctuation energy. -/
theorem error_bound (hε : 0 < ε) (u : State) :
    SquareBound phaseVolume (error ε u) (‖u‖^2) := by
  have hu := phase_bound u
  have hm : Measurable (error ε u) := hu.meas.sub
    (hu.meas.max ((continuous_sqrtM.measurable.comp measurable_snd).neg.div_const _))
  refine SquareBound.of_le hm hu.int (ae_of_all _ fun z => ?_) hu.le
  simpa only [error,sub_zero] using fault_le ε z.2 (u z) 0 (lower_nonpos hε z.2)

/-- The signed error as an L² equivalence class. -/
def residual (hε : 0 < ε) (u : State) : State :=
  (error_bound hε u).memLp.toLp (error ε u)

/-- The squared distance to the admissible half-lines. -/
def defect (hε : 0 < ε) (u : State) := ‖residual hε u‖^2

/-- The signed error agrees with its pointwise formula almost everywhere. -/
theorem residual_ae (hε : 0 < ε) (u : State) :
    residual hε u =ᵐ[phaseVolume] error ε u := (error_bound hε u).memLp.coeFn_toLp

/-- The projection is the fluctuation minus its signed error. -/
theorem projection_ae (hε : 0 < ε) (u : State) :
    (u - residual hε u : State) =ᵐ[phaseVolume] (fun z => clip ε z.2 (u z)) := by
  filter_upwards [Lp.coeFn_sub u (residual hε u),residual_ae hε u] with z hz hr
  simp only [hz,Pi.sub_apply,hr,error,fault,sub_sub_cancel]

/-- Integral formula for the squared defect. -/
theorem defect_integral (hε : 0 < ε) (u : State) :
    defect hε u = ∫ z, error ε u z ^ 2 ∂phaseVolume :=
  LerayEntropy.norm_square (error_bound hε u).memLp

/-- The defect vanishes exactly under the physical positivity condition. -/
theorem defect_zero (hε : 0 < ε) (u : State) :
    defect hε u = 0 ↔ ∀ᵐ z ∂phaseVolume, 0 ≤ M z.2 + ε * sqrtM z.2 * u z := by
  rw [defect_integral,integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (error_bound hε u).int]
  constructor
  · intro h
    filter_upwards [h] with z hz
    exact (physical_iff hε _ _).mpr ((fault_zero ε _ _).mp (sq_eq_zero_iff.mp hz))
  · intro h
    filter_upwards [h] with z hz
    exact sq_eq_zero_iff.mpr ((fault_zero ε _ _).mpr ((physical_iff hε _ _).mp hz))

/-- The squared defect is no larger than the squared distance from any
other projected state. -/
theorem defect_min (hε : 0 < ε) (u v : State) :
    defect hε u ≤ ‖u - (v - residual hε v)‖^2 := by
  let w := u - (v - residual hε v)
  have hh := LerayEntropy.norm_square (Lp.memLp w)
  rw [Lp.toLp_coeFn] at hh
  rw [defect_integral,hh]
  apply integral_mono_ae (error_bound hε u).int (Lp.memLp w).integrable_sq
  filter_upwards [Lp.coeFn_sub u (v-residual hε v),projection_ae hε v] with z hz hp
  change fault ε z.2 (u z)^2 ≤ w z ^ 2
  rw [show w z = u z - clip ε z.2 (v z) by unfold w; rw [hz,Pi.sub_apply,hp]]
  exact fault_le ε z.2 (u z) (clip ε z.2 (v z)) (le_max_right _ _)

/-- Strong continuity of the squared distance follows from the 1-Lipschitz
bound for the distance itself. -/
theorem defect_continuous (hε : 0 < ε) : Continuous (defect hε) := by
  have h : LipschitzWith 1 (fun u : State => ‖residual hε u‖) := by
    apply LipschitzWith.of_le_add
    intro u v
    refine (le_of_sq_le_sq (defect_min hε u v) (norm_nonneg _)).trans ?_
    rw [dist_eq_norm,show u - (v-residual hε v) = residual hε v + (u-v) by abel]
    exact norm_add_le _ _
  exact h.continuous.pow 2

end Positive

end BoltzmannBlowup.Fluid.H2
