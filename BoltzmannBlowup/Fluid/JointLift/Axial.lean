module

public import BoltzmannBlowup.Fluid.JointLift.Plane

/-!
# The two weights in the printed derivative bound

The packet bound pays for the whole scaled spatial coordinate.
In particular it pays for its projection on the velocity direction.
This gives exactly the axial and transverse factors of §3,
`eq:liftdecay`, also at zero velocity with the zero normal convention.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

namespace Plane

/-- The transverse vector in a packet equals the orthogonal projection
defined using the unit velocity direction. -/
theorem transverse_eq (y z : Vel) : transverse z y = project (normal z) y := by
  rw [transverse,project_apply,normal,real_inner_smul_left,real_inner_comm z y,smul_smul]
  congr 2
  rw [div_eq_mul_inv,sq,mul_inv_rev]
  ring

/-- Scalar bracket along the velocity direction. -/
def axial (K : ℝ) (y z : Vel) : ℝ :=
  Real.sqrt (1 + (⟪normal z,y⟫ / K)^2)

/-- The scaled vector bracket controls the longitudinal bracket. -/
theorem axial_le (K : ℝ) (y z : Vel) : axial K y z ≤ bracket (K⁻¹ • y) := by
  have hn : ‖normal z‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz,normal]
    exact (normal_unit hz).le
  have h : |⟪normal z,y⟫ / K| ≤ ‖K⁻¹ • y‖ := by
    rw [div_eq_inv_mul,← real_inner_smul_right]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn)
  unfold axial bracket
  apply Real.sqrt_le_sqrt
  exact add_le_add le_rfl (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2)

/-- Conversion of the packet estimate to the printed weights, with no
loss in its constant. This applies to mixed derivative bounds as well. -/
theorem weight_le {C K : ℝ} (hC : 0 < C) (hK : 0 < K) (y z : Vel) (L : ℕ) :
    C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) *
      bracket (K⁻¹ • y)^(-(L:ℝ)) ≤
    C * K^(-4:ℝ) * bracket (project (normal z) y)^(-(L:ℝ)) *
      axial K y z^(-(L:ℝ)) := by
  rw [transverse_eq]
  have hx : 0 < axial K y z := by unfold axial; positivity
  have hp := bracket_pos (project (normal z) y)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx (axial_le K y z) (by simp)) (by positivity)

/-- Estimate (3.2) for all ordinary phase derivatives of every packet. -/
theorem decay (P : Lift.Packet) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ P.K₀, ∀ y z, ‖iteratedFDeriv ℝ j (P.A K) (y,z)‖ ≤
      C * K^(-4:ℝ) * bracket (project (normal z) y)^(-(L:ℝ)) *
        axial K y z^(-(L:ℝ)) := by
  obtain ⟨C,hC,h⟩ := P.bound j L
  exact ⟨C,hC,fun K hK y z => (h K hK y z).trans
    (weight_le hC (zero_lt_one.trans_le (P.one_le.trans hK)) y z L)⟩

/-- Estimate (3.2) for simultaneous linear perturbations and velocity shifts. -/
theorem joint_decay (P : Lift.Packet) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ P.K₀, ∀ y z,
      ‖iteratedFDeriv ℝ j (fun p : (Vel →L[ℝ] Vel) × Vel =>
        P.A K (y + p.1 y, z + p.1 z + p.2)) 0‖ ≤
      C * K^(-4:ℝ) * bracket (project (normal z) y)^(-(L:ℝ)) *
        axial K y z^(-(L:ℝ)) := by
  obtain ⟨C,hC,h⟩ := P.joint_bound j L
  exact ⟨C,hC,fun K hK y z => (h K hK y z).trans
    (weight_le hC (zero_lt_one.trans_le (P.one_le.trans hK)) y z L)⟩

end Plane

end BoltzmannBlowup.Fluid.JointLift
