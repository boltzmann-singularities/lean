module

public import BoltzmannBlowup.Fluid.HeatExpansion.Scalar

/-!
# The vector fifth-order thermal correction

The quadratic temperature term in §2 (`sec:regular`) produces
a degree-five odd polynomial under spatial transport. The outgoing
squared speeds are affine in the direction, and the odd powers of
that direction cancel between the particles. Only angular covariance
is needed to prove `linear_quintic`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion

/-- Radial factor in the quadratic thermal flux. -/
def factor (v : Vel) : ℝ := C v ^ 2 + 2 * offset v

/-- Degree-five vector mode contracted against a fixed vector. -/
def quintic (a v : Vel) : ℝ := factor v * ⟪v,a⟫

/-- The radial factor has an explicit polynomial form. -/
theorem factor_eq (v : Vel) :
    factor v = (‖v‖ ^ 4 - 14 * ‖v‖ ^ 2 + 35) / 4 := by
  unfold factor C offset
  ring

/-- Temperate growth of the radial factor. -/
theorem temperate_factor : Function.HasTemperateGrowth factor :=
  (temperate_C.pow 2).add ((Function.HasTemperateGrowth.const _).mul linear_offset.growth)

private theorem projection_pair (a v w : Vel) (σ : Direction) :
    ⟪postV v w σ.val,a⟫ = (⟪v+w,a⟫ + ‖v-w‖ * ⟪σ.val,a⟫) / 2 ∧
    ⟪postW v w σ.val,a⟫ = (⟪v+w,a⟫ - ‖v-w‖ * ⟪σ.val,a⟫) / 2 := by
  simp only [postV,postW,real_inner_smul_left,inner_add_left,inner_sub_left]
  constructor <;> ring

private def gain (a v w : Vel) : ℝ :=
  let X := ‖v‖ ^ 2 + ‖w‖ ^ 2
  let d := ⟪v,w⟫
  (X ^ 2 / 8 - X * d / 12 - d ^ 2 / 12 - 7 * X / 3 + 7 * d / 6 + 35 / 4) * ⟪v+w,a⟫

private theorem angular_quintic (a v w : Vel) :
    Angular (postPair (quintic a) v w) (gain a v w) := by
  let X := ‖v‖ ^ 2 + ‖w‖ ^ 2
  let Y := ⟪v+w,a⟫
  let R := ‖v-w‖
  have h := ((angular_const ((X ^ 2 / 16 - 7 * X / 4 + 35 / 4) * Y)).add
    ((angular_pair (v+w) (v+w)).scale (R ^ 2 * Y / 16))).add
    ((angular_pair (v+w) a).scale (R ^ 2 * (X / 8 - 7 / 4)))
  refine h.congr ?_ ?_
  · intro σ
    unfold X Y R postPair quintic factor C offset
    rw [(speed_pair v w σ).1,(speed_pair v w σ).2,
      (projection_pair a v w σ).1,(projection_pair a v w σ).2]
    ring
  · unfold X Y R gain
    rw [real_inner_self_eq_norm_sq,norm_add_sq_real,norm_sub_sq_real]
    ring

private theorem fourth_mixed (a : Vel) :
    Gaussian (fun w => ‖w‖ ^ 2 * ‖w‖ ^ 2 * ⟪w,a⟫) 0 := by
  have h := Function.hasTemperateGrowth_norm_sq Vel
  refine gaussian_odd ((h.mul h).mul (temperate_inner_right a)) ?_
  simp only [norm_neg,inner_neg_left,mul_neg,implies_true]

private theorem partner_quintic (a v : Vel) :
    Gaussian (gain a v) (quintic a v / 2) := by
  have h₀ := (gaussian_const ⟪v,a⟫).add (gaussian_linear a)
  have h₂ := (gaussian_energy.scale ⟪v,a⟫).add (gaussian_energy_linear a)
  have h₄ := (gaussian_fourth.scale ⟪v,a⟫).add (fourth_mixed a)
  have h₁ := ((gaussian_linear v).scale ⟪v,a⟫).add (gaussian_pair v a)
  have h₃ := ((gaussian_energy_linear v).scale ⟪v,a⟫).add (gaussian_energy_pair v a)
  have hd := ((gaussian_pair v v).scale ⟪v,a⟫).add (gaussian_triple v v a)
  have h := (((((h₀.scale (‖v‖ ^ 4 / 8 - 7 * ‖v‖ ^ 2 / 3 + 35 / 4)).add
    (h₂.scale (‖v‖ ^ 2 / 4 - 7 / 3))).add (h₄.scale (1/8))).add
    (h₁.scale (7 / 6 - ‖v‖ ^ 2 / 12))).sub (h₃.scale (1/12))).sub (hd.scale (1/12))
  refine h.congr ?_ ?_
  · intro w
    unfold gain
    rw [real_inner_comm v w,inner_add_left]
    ring
  · rw [real_inner_self_eq_norm_sq,quintic,factor_eq]
    ring

/-- On this vector mode the linearised collision operator has eigenvalue one half. -/
theorem linear_quintic (a : Vel) :
    LinearAction (quintic a) (fun v => quintic a v / 2) := by
  have hg : Function.HasTemperateGrowth (quintic a) :=
    temperate_factor.mul (temperate_inner_right a)
  have hm : Gaussian (quintic a) 0 := gaussian_odd hg fun v => by
    simp only [quintic,factor_eq,norm_neg,inner_neg_left,mul_neg]
  exact LinearAction.of_averages hg hm (angular_quintic a) (partner_quintic a)
    (fun _ => by ring)

/-- Collision preimage of the quadratic thermal remainder. -/
theorem linear_form_quintic (b : Row) :
    LinearAction (fun v => 2 * factor v * form b v) (fun v => factor v * form b v) := by
  have h := LinearAction.sum Finset.univ fun i : Idx =>
    (linear_quintic (axis i)).scale (2 * b i)
  refine h.congr ?_ ?_
  all_goals
    intro v
    simp only [quintic,inner_axis,form,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end BoltzmannBlowup.Fluid.Thermal.Profile
