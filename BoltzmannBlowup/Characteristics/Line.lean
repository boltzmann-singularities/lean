module

public import BoltzmannBlowup.Conventions
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

/-!
# Integration along a line

Section 2, the time integration step in `eq:line`. With `u = w - v`, the
partner Gaussian is estimated by projecting onto the direction of `u`.
The bound is independent of the position `Y`. The diagonal `w = v` is
excluded here, before integrating in the partner velocity.

§2.2, `eq:line` (2.2). The bound in `gaussian_line_bound_on` is uniform
over all finite upper endpoints because `line_projection` provides an
integrable majorant on the whole real line.
-/

@[expose] public section

open MeasureTheory

namespace BoltzmannBlowup

/-- Projecting onto the line gives a scalar Gaussian centred at the
time of closest approach to the origin. -/
theorem line_projection (Y u : Vel) (hu : u ≠ 0) (s : ℝ) :
    ‖u‖ ^ 2 * (s - (1 + inner ℝ Y u / ‖u‖ ^ 2)) ^ 2 ≤ ‖Y + (1 - s) • u‖ ^ 2 := by
  have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  let a := 1 + inner ℝ Y u / ‖u‖ ^ 2
  have he : inner ℝ (Y + (1 - s) • u) u = (a - s) * ‖u‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    unfold a
    rw [sub_mul (1 + inner ℝ Y u / ‖u‖ ^ 2) s, add_mul, div_mul_cancel₀ _ hp.ne']
    ring
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    ‖u‖ ^ 2 * (s - a) ^ 2 * ‖u‖ ^ 2 = (inner ℝ (Y + (1 - s) • u) u) ^ 2 := by
      rw [he]
      ring
    _ ≤ (‖Y + (1 - s) • u‖ * ‖u‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖Y + (1 - s) • u‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _

/-- The time integral of the partner Gaussian on `[0,T]` in `eq:line`.
Only nonzero relative velocity is required. -/
theorem gaussian_line_bound_on (T : ℝ) (Y u : Vel) (hu : u ≠ 0) :
    (∫ s : ℝ in Set.Icc 0 T, Real.exp (-(‖Y + (1 - s) • u‖ ^ 2))) ≤
      Real.sqrt Real.pi / ‖u‖ := by
  let a := 1 + inner ℝ Y u / ‖u‖ ^ 2
  let g := fun s : ℝ => Real.exp (-(‖u‖ ^ 2) * s ^ 2)
  have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hg : Integrable (fun s : ℝ => g (s - a)) :=
    (integrable_exp_neg_mul_sq hp).comp_sub_right a
  calc
    _ ≤ ∫ s : ℝ in Set.Icc 0 T, g (s - a) := by
      refine setIntegral_mono_of_nonneg (fun _ _ => (Real.exp_pos _).le) ?_ hg.integrableOn
      intro s _
      unfold g
      rw [Real.exp_le_exp, neg_mul]
      exact neg_le_neg (line_projection Y u hu s)
    _ ≤ ∫ s : ℝ, g (s - a) :=
      setIntegral_le_integral hg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    _ = ∫ s : ℝ, g s := integral_sub_right_eq_self g a
    _ = Real.sqrt (Real.pi / ‖u‖ ^ 2) := integral_gaussian (‖u‖ ^ 2)
    _ = Real.sqrt Real.pi / ‖u‖ := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (norm_nonneg _)]

/-- The estimate in `eq:line` on the interval `[0,2]`. -/
theorem gaussian_line_bound (Y u : Vel) (hu : u ≠ 0) :
    (∫ s : ℝ in Set.Icc 0 2, Real.exp (-(‖Y + (1 - s) • u‖ ^ 2))) ≤
      Real.sqrt Real.pi / ‖u‖ :=
  gaussian_line_bound_on 2 Y u hu

end BoltzmannBlowup
