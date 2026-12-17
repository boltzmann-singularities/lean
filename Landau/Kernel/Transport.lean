module

public import Landau.Kernel.Bounds
public import Landau.Construction.Estimates

/-!
# Using the scalar estimates in physical coordinates

The substitutions u = v − w and y = x + s v convert the bounds
`eq:kernel` and `eq:Hj` of §§2 and 4 into estimates for physical
velocity slices. We keep the absolute integrability statements in
these coordinates. `kernel_rate_le` expresses the improved estimate
using the minimum in `eq:rhs`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace Landau

/-- In the relative velocity variable, y − s u is x + s w. -/
theorem shift_sub_partner (s : ℝ) (x v w : Vel) :
    shift s (x + s • v, v) (v - w) = (x + s • w, w) := by
  simp only [shift, smul_sub, sub_sub_cancel, add_sub_assoc]

/-- Relative and partner velocities give the same Coulomb integral. -/
theorem potential_eq_partner (s : ℝ) (x v : Vel) :
    potential s (x + s • v) v = ∫ w, ‖v - w‖⁻¹ * P (x + s • w) w := by
  rw [potential, ← integral_sub_left_eq_self (coulomb s (x + s • v) v) volume v]
  simp only [coulomb, smul_sub, sub_sub_cancel, add_sub_assoc]

/-- Integrability of the scalar kernel in physical coordinates. -/
theorem coulomb_partner_integrable {s : ℝ} (hs : 0 < s) (x v : Vel) :
    Integrable (fun w => ‖v - w‖⁻¹ * P (x + s • w) w) := by
  simpa only [coulomb, smul_sub, sub_sub_cancel, add_sub_assoc] using
    (coulomb_integrable hs (x + s • v) v).comp_sub_left v

/-- Physical velocity form of the improved derivative envelope from `eq:Hj`. -/
theorem Hj_partner {s : ℝ} (hs : 0 < s) (x v : Vel) {j : ℕ} (hj : j ∈ Icc 1 3) :
    Integrable (fun w => ‖v - w‖⁻¹ * P (x + s • w) w * D (bracket w) ^ j) ∧
    (∫ w, ‖v - w‖⁻¹ * P (x + s • w) w * D (bracket w) ^ j) ≤ 32 * π * Hstar j s := by
  have h := (Kernel.weighted_bound hs (x + s • v) v hj).shift v
  simpa only [coulomb, smul_sub, sub_sub_cancel, add_sub_assoc] using And.intro h.integrable h.le

/-- The scalar estimate in the form used for the time derivative bound (3.2). -/
theorem kernel_rate_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    lam s y v ^ 2 * potential s y v ≤ kernelConstant * Rate s v := by
  rw [Rate, mul_min_of_nonneg _ _ kernelConstant_pos.le]
  refine le_min ((le_add_of_nonneg_right ?_).trans (kernel_quarter_le hs y v))
    ((kernel_velocity_le hs y v).trans_eq (mul_assoc _ _ _))
  exact integral_nonneg fun u => mul_nonneg (coulomb_nonneg _ _ _ u) (sq_nonneg _)

/-- Physical-coordinate estimate for the potential including both costs from `eq:kernel`. -/
theorem kernel_partner {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (x v : Vel) :
    Integrable (fun w => ‖v - w‖⁻¹ * P (x + s • w) w * lam s (x + s • w) w ^ 2) ∧
    lam s (x + s • v) v ^ 2 * (∫ w, ‖v - w‖⁻¹ * P (x + s • w) w) +
      (∫ w, ‖v - w‖⁻¹ * P (x + s • w) w * lam s (x + s • w) w ^ 2) ≤
        kernelConstant * Lambda s ^ (1 / 4 : ℝ) ∧
    lam s (x + s • v) v ^ 2 * (∫ w, ‖v - w‖⁻¹ * P (x + s • w) w) ≤
      kernelConstant * Rate s v := by
  rw [← potential_eq_partner]
  refine ⟨?_, ?_, kernel_rate_le hs _ _⟩
  · simpa only [coulomb, smul_sub, sub_sub_cancel, add_sub_assoc] using
      (coulomb_weight_integrable hs.1 (x + s • v) v).comp_sub_left v
  · have h := kernel_quarter_le hs (x + s • v) v
    rw [← integral_sub_left_eq_self _ volume v] at h
    simpa only [coulomb, smul_sub, sub_sub_cancel, add_sub_assoc] using h

end Landau
