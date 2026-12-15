module

public import BoltzmannBlowup.Fluid.Lift.API
public import BoltzmannBlowup.Characteristics.Cylinder
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Transverse coordinates for incoming particles

For the spatial cutoff in `eq:pulse` we multiply the transverse
projection by the squared norm of its direction. This removes the
singularity at zero without changing the support estimates on the
annulus. The angular bound of `sec:inverse` follows from the ordinary
volume of a cylinder in velocity space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

open Lift

/-- The coordinate unit vectors have length one. -/
theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

/-- The velocity bracket is at least one. -/
theorem one_le_bracket (x : Vel) : 1 ≤ bracket x :=
  Real.le_sqrt_of_sq_le (by simp)

/-- Euclidean length is bounded by the velocity bracket. -/
theorem norm_le_bracket (x : Vel) : ‖x‖ ≤ bracket x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- An upper bound for the bracket by the inhomogeneous norm. -/
theorem bracket_le (x : Vel) : bracket x ≤ 1 + ‖x‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩

/-- Polynomial version of the transverse projection. -/
def wedge (w y : Vel) : Vel := ⟪w,w⟫ • y - ⟪y,w⟫ • w

/-- The polynomial map is smooth in both variables. -/
theorem wedge_smooth : ContDiff ℝ ∞ (Function.uncurry wedge) := by
  unfold Function.uncurry wedge
  exact ((contDiff_fst.inner ℝ contDiff_fst).smul contDiff_snd).sub
    ((contDiff_snd.inner ℝ contDiff_fst).smul contDiff_fst)

/-- The transverse coordinate does not change along a flight. -/
theorem wedge_add_smul (w y : Vel) (a : ℝ) : wedge w (y + a • w) = wedge w y := by
  rw [wedge, wedge, inner_add_left, real_inner_smul_left, smul_add, add_smul,
    smul_smul, mul_comm ⟪w,w⟫]
  abel

/-- Subtracting an axial vector leaves the transverse coordinate unchanged. -/
theorem wedge_sub_smul (w y : Vel) (a : ℝ) : wedge w (y - a • w) = wedge w y := by
  rw [sub_eq_add_neg, ← neg_smul, wedge_add_smul]

/-- Reversing a velocity leaves its transverse projection unchanged. -/
theorem wedge_neg (w y : Vel) : wedge (-w) y = wedge w y := by
  simp only [wedge, inner_neg_left, inner_neg_right, neg_neg, neg_smul, smul_neg]

/-- Linearity in the spatial argument. -/
theorem wedge_smul (w y : Vel) (a : ℝ) : wedge w (a • y) = a • wedge w y := by
  rw [wedge, wedge, real_inner_smul_left, smul_sub, smul_smul, smul_smul, smul_smul,
    mul_comm ⟪w,w⟫]

/-- Relation with the projection used in `eq:liftdecay`. -/
theorem wedge_eq (w y : Vel) : wedge w y = ‖w‖^2 • transverse w y := by
  by_cases hw : w = 0
  · simp [hw, wedge, transverse]
  have h : ‖w‖^2 ≠ 0 := by positivity
  rw [wedge, transverse, real_inner_self_eq_norm_sq, smul_sub, smul_smul,
    mul_div_cancel₀ _ h]

/-- Bound for the polynomial coordinate at spatial scale one. -/
theorem norm_wedge (w y : Vel) : ‖wedge w y‖ = ‖w‖^2 * ‖transverse w y‖ := by
  rw [wedge_eq, norm_smul_of_nonneg (sq_nonneg _)]

/-- Pythagorean expression for the area of the parallelogram. -/
theorem area_sq (w y : Vel) :
    (‖w‖ * ‖transverse w y‖)^2 = ‖w‖^2 * ‖y‖^2 - ⟪y,w⟫^2 := by
  by_cases hw : w = 0
  · simp [hw]
  have hn := norm_ne_zero_iff.mpr hw
  rw [transverse, mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- A projection onto the transverse plane never increases the norm. -/
theorem transverse_le (w y : Vel) : ‖transverse w y‖ ≤ ‖y‖ := by
  by_cases hw : w = 0
  · simp [hw, transverse]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw)
  rw [← sq_le_sq₀ (by positivity) (by positivity), area_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

/-- The area bound can also be read with the position as the axis. -/
theorem area_swap (w y : Vel) :
    ‖w‖ * ‖transverse w y‖ = ‖y‖ * ‖transverse y w‖ := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), area_sq, area_sq, real_inner_comm y w,
    mul_comm (‖w‖^2)]

/-- Changing the length of a nonzero direction does not change its projection. -/
theorem transverse_smul {a : ℝ} (ha : 0 < a) (w y : Vel) :
    transverse (a • w) y = transverse w y := by
  by_cases hw : w = 0
  · simp [hw]
  have hn := norm_ne_zero_iff.mpr hw
  rw [transverse, transverse, real_inner_smul_right, norm_smul_of_nonneg ha.le, smul_smul]
  congr 2
  field_simp

/-- The transverse projection is homogeneous in the projected vector. -/
theorem transverse_smul_right (w y : Vel) (a : ℝ) :
    transverse w (a • y) = a • transverse w y := by
  rw [transverse, transverse, real_inner_smul_left, smul_sub, smul_smul, mul_div_assoc]

/-- A unit vector in the preferred direction, with arbitrary choice when it vanishes. -/
theorem exists_unit_axis (z : Vel) : ∃ e : Metric.sphere (0 : Vel) 1,
    ∀ y : Vel, ‖y - ⟪e.val,y⟫ • e.val‖ ≤ ‖transverse z y‖ := by
  have hunit (e : Vel) (he : ‖e‖ = 1) (y : Vel) :
      y - ⟪e,y⟫ • e = transverse e y := by
    simp only [transverse, he, one_pow, div_one, real_inner_comm e y]
  by_cases hz : z = 0
  · refine ⟨⟨axis 0, by rw [Metric.mem_sphere, dist_zero_right, axis_norm]⟩, fun y => ?_⟩
    rw [hunit _ (axis_norm 0)]
    simpa only [hz, transverse, inner_zero_right, zero_div, zero_smul, sub_zero]
      using transverse_le (axis 0) y
  have hn := norm_pos_iff.mpr hz
  have he : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  refine ⟨⟨_, by rw [Metric.mem_sphere, dist_zero_right, he]⟩, fun y => ?_⟩
  rw [hunit _ he, transverse_smul (inv_pos.mpr hn)]

/-- Integral estimate for a bounded function supported in a cylinder. -/
theorem integral_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vel → E} {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (z : Vel)
    (hf : ∀ y, ‖f y‖ ≤ C)
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ A ∧ ‖transverse z y‖ ≤ B) :
    ‖∫ y, f y‖ ≤ C * (16 * Real.pi * A * B^2) := by
  obtain ⟨e, he⟩ := exists_unit_axis z
  let s : Set Vel := {y | ‖⟪e.val,y⟫‖ < 2*A ∧ ‖y - ⟪e.val,y⟫ • e.val‖ < 2*B}
  have h : volume s = ENNReal.ofReal (16 * Real.pi * A * B^2) := by
    unfold s
    rw [cylinder_volume e (by positivity) (by positivity)]
    congr 1
    ring
  have hc : ∀ y ∉ s, f y = 0 := by
    intro y hy
    by_contra hn
    obtain ⟨h₁, h₂⟩ := hs y hn
    have hu : ‖e.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using e.property
    have hi := norm_inner_le_norm (𝕜 := ℝ) e.val y
    rw [hu, one_mul] at hi
    exact hy ⟨by linarith, by linarith [he y]⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hc]
  refine (norm_setIntegral_le_of_norm_le_const (by rw [h]; finiteness) (fun y _ => hf y)).trans ?_
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

/-- The n-th correction occupies only a narrow set of angular directions.
The estimate also applies to the velocity integral of a spatial derivative. -/
theorem integral_angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vel → E} {R C : ℝ} (hR : 1 ≤ R) (y : Vel)
    (hf : ∀ w, ‖f w‖ ≤ C)
    (hs : ∀ w, f w ≠ 0 → 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ ‖wedge w y‖ ≤ 2*R) :
    ‖∫ w, f w‖ ≤ C * (4096 * Real.pi * R^2 * bracket y^(-2:ℝ)) := by
  have hb := bracket_pos y
  have h (w : Vel) (hw : f w ≠ 0) : ‖w‖ ≤ 4 ∧ ‖transverse y w‖ ≤ 8*R/bracket y := by
    obtain ⟨hl, hu, ht⟩ := hs w hw
    rw [norm_wedge, sq, mul_assoc, area_swap] at ht
    have h₁ := (transverse_le y w).trans hu
    have h₂ : ‖y‖ * ‖transverse y w‖ ≤ 4*R := by
      linarith only [ht, mul_le_mul_of_nonneg_right hl
        (mul_nonneg (norm_nonneg y) (norm_nonneg (transverse y w)))]
    refine ⟨hu, (le_div_iff₀ hb).mpr ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (bracket_le y) (norm_nonneg _)).trans (by
      linarith only [h₁, h₂, hR])
  refine (integral_tube (by norm_num) (by positivity) y hf h).trans_eq ?_
  rw [Real.rpow_neg hb.le, Real.rpow_ofNat]
  ring

end BoltzmannBlowup.Fluid.Pulse
