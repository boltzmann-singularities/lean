module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Kernel
public import BoltzmannBlowup.Fluid.Pulse.SpatialError

/-!
# Frozen Gaussian density at the centre

§6.2, `eq:diff`. Split the Gaussian into a transverse part and an axial part.
Keeping the transverse Gaussian when freezing the axial factors only increases
the density drop. The same fixed open velocity patch gives a positive lower
bound for the density at the origin and for the drop across a shell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Gap

open Pulse Lift Paired

/-- A fixed lower bound for the frozen Gaussian and axial weight together. -/
def floorValue : ℝ := Real.exp (-9) * ((10:ℝ)^12)⁻¹

/-- The bound does not depend on the velocity shell. -/
theorem floorValue_pos : 0 < floorValue := by
  unfold floorValue
  positivity

/-- With travel at most one axial length, the frozen axial factor is bounded
from below on a fixed ball of normalised velocities. -/
theorem line_floor {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hu : L ≤ axialScale n)
    {w : Vel} (hw : ‖w‖ ≤ 3) : floorValue ≤ line n (L * ‖w‖) := by
  have hb := axialScale_pos n
  have hr := radius_pos n
  have ht : ‖L * ‖w‖ / axialScale n‖ ≤ 3 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hb, mul_comm (3:ℝ)]
    exact mul_le_mul hu hw (norm_nonneg _) hb.le
  have ht' : ‖L * ‖w‖ / axialScale n‖ ^ 2 ≤ 9 := by
    nlinarith only [norm_nonneg (L * ‖w‖ / axialScale n), ht]
  have hρ : (radius n * axialScale n)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) (radius_mul_axialScale n)
  rw [line, factor, floorValue]
  refine mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ?_))
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr ?_) (by positivity) (by positivity)
  · exact (mul_le_of_le_one_left (sq_nonneg _) hρ).trans ht'
  · exact pow_le_pow_left₀ (by positivity) (by linarith only [ht']) _

/-- The normalised kernel at the origin is exactly the frozen axial factor
times the velocity cutoff. -/
theorem at_center (n : ℕ) (L : ℝ) (w : Vel) :
    kernel n L 0 w = ζ ‖w‖ * line n (L * ‖w‖) := by
  simp [kernel, transverse, GaussianPulse.axial, factor]

/-- The positive mass at the origin on the transverse patch. -/
theorem center_floor {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hu : L ≤ axialScale n)
    {w : Vel} (hw : w ∈ transverseSet) : floorValue ≤ kernel n L 0 w := by
  rw [at_center, ζ_one hw.1 hw.2.1, one_mul]
  exact line_floor hL hu hw.2.1

/-- A uniform transverse displacement in packet coordinates. -/
def Apart (y : Vel) : Prop := ∀ w ∈ transverseSet, (1:ℝ)/9 ≤ ‖transverse w y‖

/-- At the matching dyadic scale both spatial test points have this displacement. -/
theorem apart_points (n : ℕ) :
    Apart (sc n 1 • (radius n • axis 0)) ∧ Apart (sc n 1 • -(radius n • axis 0)) := by
  have he : sc n 1 • (radius n • axis 0) = axis 0 := by
    rw [smul_smul, radius, sc_mul, add_neg_cancel, sc_zero, one_smul]
  have h : Apart (axis 0) := by
    intro w hw
    have hk := hw.2.2
    rw [norm_wedge] at hk
    have hb : ‖w‖^2 ≤ 9 := by nlinarith only [norm_nonneg w,hw.2.1]
    linarith only [hk, mul_le_mul_of_nonneg_right hb (norm_nonneg (transverse w (axis 0)))]
  rw [smul_neg, he]
  refine ⟨h, fun w hw => ?_⟩
  rw [← neg_one_smul ℝ (axis 0), transverse_smul_right, neg_one_smul, norm_neg]
  exact h w hw

private theorem factor_loss {x : Vel} (hx : (1:ℝ)/9 ≤ ‖x‖) (ρ : ℝ) :
    (1:ℝ)/82 ≤ 1 - factor ρ x := by
  have h : 82/81 ≤ (1 + ‖x‖ ^ 2)^12 :=
    le_trans (by nlinarith only [hx]) (le_self_pow₀
      (le_add_of_nonneg_right (sq_nonneg ‖x‖)) (by norm_num))
  have hu := (le_abs_self _).trans ((factor_bound ρ x).trans
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr h))
  linarith only [hu]

/-- The loss of the transverse factor with all axial terms frozen at the centre. -/
def drop (n : ℕ) (L : ℝ) (y w : Vel) : ℝ :=
  ζ ‖w‖ * (1 - factor (radius n) (transverse w y)) * line n (L * ‖w‖)

/-- Every frozen term contributes with a favourable sign. -/
theorem drop_nonneg (n : ℕ) (L : ℝ) (y w : Vel) : 0 ≤ drop n L y w := by
  refine mul_nonneg (mul_nonneg (ζ_nonneg _)
    (sub_nonneg.mpr ((le_abs_self _).trans (factor_abs_le_one _ _)))) ?_
  unfold line factor
  positivity

/-- A quantitative drop on the matching shell. -/
theorem drop_floor {n : ℕ} {L : ℝ} {y w : Vel} (hL : 0 ≤ L) (hu : L ≤ axialScale n)
    (hy : Apart y) (hw : w ∈ transverseSet) :
    floorValue / 82 ≤ drop n L y w := by
  rw [drop, ζ_one hw.1 hw.2.1, one_mul, div_eq_inv_mul, ← one_div]
  exact mul_le_mul (factor_loss (hy w hw) _) (line_floor hL hu hw.2.1) floorValue_pos.le
    (le_trans (by norm_num) (factor_loss (hy w hw) _))

end BoltzmannBlowup.Fluid.GaussianPulse.Gap
