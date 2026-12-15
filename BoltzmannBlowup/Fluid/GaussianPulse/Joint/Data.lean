module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Action

/-!
# Compact coefficients for the moving direction

The velocity change at fixed free position in §5 (`eq:control`)
can cost the length of the packet position. Scaling by the physical
position in `parameter` keeps the coefficient of this change bounded.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

variable {n : ℕ} {p : Phase}

/-- The normalised translation amplitude is nonnegative. -/
theorem drift_nonneg (n : ℕ) (p : Phase) : 0 ≤ drift n p := by
  have hr := radius_pos n
  have hc := one_le_cost n p
  unfold drift
  positivity

private theorem drift_eq (n : ℕ) (p : Phase) : drift n p = Jets.turn n p * Jets.width n p := by
  rw [drift, cost_inv, Jets.turn, Jets.step]
  ring

/-- Uniformly bounded translation in normalised velocity. -/
theorem drift_le (h : speed n/2 ≤ ‖p.2‖) : drift n p ≤ 2 := by
  rw [drift_eq]
  have ht : 0 ≤ Jets.turn n p :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Jets.step_pos n p).le
  exact (mul_le_of_le_one_right ht (Jets.width_le n p)).trans
    ((le_abs_self _).trans (Jets.turn_le h))

/-- The translation coefficient controls the entire initial position. -/
theorem drift_mul (h : speed n/2 ≤ ‖p.2‖) : drift n p * ‖p.1‖ ≤ 2 := by
  rw [← norm_smul_of_nonneg (drift_nonneg _ _), drift_eq, mul_comm, mul_smul,
    norm_smul_of_nonneg (Jets.width_pos n p).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Jets.width_le n p)).trans (Jets.turn_mul_le h)

/-- A common compact ball for the direction data. -/
theorem data_le (h : speed n/2 ≤ ‖p.2‖) : ‖data n p‖ ≤ 4 := by
  have hc := one_le_cost n p
  simp only [data,Prod.norm_def,Jets.unit_norm h,Real.norm_of_nonneg (drift_nonneg n p),
    Real.norm_of_nonneg (show 0 ≤ (cost n p)⁻¹ by positivity)]
  exact max_le (by norm_num) (max_le ((inv_le_one_of_one_le₀ hc).trans (by norm_num))
    ((drift_le h).trans (by norm_num)))

/-- At the base point the normalised velocity is a unit vector. -/
theorem direction_unit (h : speed n/2 ≤ ‖p.2‖) (ε : ℝ) (a : Motion) :
    ‖direction (data n p) (parameter ε (cost n p) a 0)‖ = 1 := by
  rw [direction_eq, move_zero]
  exact Jets.unit_norm h

/-- The moving direction stays nonzero in a neighbourhood of the origin. -/
theorem direction_ne (h : speed n/2 ≤ ‖p.2‖) (ε : ℝ) (a : Motion) :
    ∀ᶠ q in 𝓝 (0:Phase), 0 < ‖direction (data n p) (parameter ε (cost n p) a q)‖ := by
  have hc : Continuous (fun q => direction (data n p) (parameter ε (cost n p) a q)) :=
    direction_smooth.continuous.comp
      (continuous_const.prodMk (parameter_smooth ε (cost n p) a).continuous)
  exact (hc.norm.tendsto _).eventually (lt_mem_nhds (by
    rw [direction_unit h]
    norm_num))

/-- Exact effects of a similarity on a scalar product. -/
theorem inner_eq (a : Motion) (q : Phase) (x y : Vel) {w : Vel} (hw : ‖w‖ = 1) :
    ⟪a.A q x,a.A q y⟫ = ‖a.A q w‖^2 * ⟪x,y⟫ := by
  obtain ⟨O,hO⟩ := a.similar q
  rw [hO, hO, hO, real_inner_smul_left, real_inner_smul_right, O.inner_map_map,
    norm_smul_of_nonneg (a.pos q).le, O.norm_map, hw]
  ring

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
