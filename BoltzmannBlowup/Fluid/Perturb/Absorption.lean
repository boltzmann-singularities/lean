module

public import BoltzmannBlowup.Fluid.Perturb.Action
public import BoltzmannBlowup.Fluid.Perturb.Output

/-!
# The absorption multiplier along fast flights

We compare the multiplier in `eq:split` with its value for a uniform
unit background and control the derivative of the multiplier. This
separates the two contributions in `eq:error`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B c δ t D L : ℝ} {F G H : Gas} {d : Bool} {x v : Vel}

/-- The multiplier of the free pulse in (5.2). -/
def coefficient (ε T : ℝ) (F : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  Real.exp (T / ε^2 - (ε^2)⁻¹ * action ε F t x v)

/-- The flight estimate on the integral of the excess density. -/
def Attenuation (ε T : ℝ) (F : Gas) : Prop :=
  ∃ L > (0:ℝ), ∀ t ∈ Ico 0 T, ∀ x v, |action ε F t x v - t| ≤ L * bracket v ^ (-transportB)

/-- Nonnegativity of the integrated density. -/
theorem action_nonneg (h : Perturbation ε T U B c δ d G H F) (ht : t ∈ Icc 0 U)
    (x v : Vel) : 0 ≤ action ε F t x v := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact integral_nonneg (fun _ => (h.positive s (Icc_subset_Icc_right ht.2 hs) _ _).le)

/-- The initial compensation is an upper bound on the multiplier. -/
theorem coefficient_le (h : 0 ≤ action ε F t x v) :
    coefficient ε T F t x v ≤ Real.exp (T / ε^2) :=
  Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg (by positivity) h))

private theorem exp_lip {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a-b| := by
  have h : ∀ y ∈ Iic M, ‖deriv Real.exp y‖ ≤ Real.exp M := by
    intro y hy
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hy
  simpa only [Real.norm_eq_abs] using
    (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (Real.hasDerivAt_exp y).differentiableAt) h hb ha

/-- The difference in absorption gains the velocity factor of the excess density. -/
theorem coefficient_error (ht : 0 ≤ t) (h : 0 ≤ action ε F t x v)
    (he : |action ε F t x v - t| ≤ L * bracket v ^ (-transportB)) :
    |coefficient ε T F t x v - leading ε T t| ≤
      (Real.exp (T/ε^2) * (ε^2)⁻¹ * L) * bracket v ^ (-transportB) := by
  have hi : 0 ≤ (ε^2)⁻¹ := by positivity
  have ha := sub_le_self (T/ε^2) (mul_nonneg hi h)
  have hb : (T-t)/ε^2 ≤ T/ε^2 :=
    div_le_div_of_nonneg_right (sub_le_self _ ht) (sq_nonneg _)
  refine (exp_lip ha hb).trans ?_
  rw [show T/ε^2 - (ε^2)⁻¹ * action ε F t x v - (T-t)/ε^2 =
    -((ε^2)⁻¹ * (action ε F t x v-t)) by ring, abs_neg, abs_mul, abs_of_nonneg hi]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hi)
    (Real.exp_pos _).le).trans_eq (by ring)

/-- The derivative of absorption costs only a uniform constant. -/
theorem coefficient_derivative (h : 0 ≤ action ε F t x v)
    (hd : DifferentiableAt ℝ (fun y => action ε F t y v) x)
    (hb : ‖fderiv ℝ (fun y => action ε F t y v) x‖ ≤ D) :
    DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x ∧
    ‖fderiv ℝ (fun y => coefficient ε T F t y v) x‖ ≤ Real.exp (T/ε^2) * ((ε^2)⁻¹ * D) := by
  have h' := ((hd.hasFDerivAt.const_mul ((ε^2)⁻¹)).const_sub (T/ε^2)).exp
  refine ⟨h'.differentiableAt,?_⟩
  unfold coefficient
  rw [h'.fderiv, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (ε^2)⁻¹)]
  exact mul_le_mul (coefficient_le h) (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity) (Real.exp_pos _).le

/-- Restriction to any coordinate direction cannot increase the derivative norm. -/
theorem abs_axis_le {φ : Vel → ℝ} (x : Vel) (i : Fin 3) :
    |fderiv ℝ φ x (axis i)| ≤ ‖fderiv ℝ φ x‖ := by
  simpa [Real.norm_eq_abs,axis] using (fderiv ℝ φ x).le_opNorm (axis i)

/-- Product rule for the attenuated pulse in a coordinate direction. -/
theorem pulse_dx (hH : Pulse.Bounds ε T δ d H) (t : ℝ)
    (hc : DifferentiableAt ℝ (fun y => coefficient ε T F t y v) x) (i : Fin 3) :
    Pulse.dx (pulse ε T H F) i t x v =
      H t x v * Pulse.dx (coefficient ε T F) i t x v +
      coefficient ε T F t x v * Pulse.dx H i t x v := by
  have hh := spatial_differentiable ((hH.smooth t).differentiable (by simp)) v x
  change fderiv ℝ ((fun y => H t y v) * (fun y => coefficient ε T F t y v)) x (axis i) = _
  rw [fderiv_mul hh hc]
  rfl

end BoltzmannBlowup.Fluid.Perturb
