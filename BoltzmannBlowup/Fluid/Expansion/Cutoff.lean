module

public import BoltzmannBlowup.Fluid.Expansion.Coefficients
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Slowly varying thermal cutoffs

Instead of solving an auxiliary heat equation in §2 (`sec:regular`,
`eq:approx`), we dilate a fixed bump by the square of a large radius.
The Hessian has L² norm of order the inverse radius and the gradient
is small in the supremum norm. These two estimates are uniform for
all additional spatial derivatives. Main declarations
`cutoff_gradient` and `cutoff_hessian`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

/-- A scale parameter whose square is the physical cutoff radius. -/
abbrev Radius := {r : ℝ // 1 ≤ r}

/-- Strict positivity of every allowed scale. -/
theorem radius_pos (r : Radius) : 0 < r.val := zero_lt_one.trans_le r.property

/-- Fixed unit plateau for the thermal amplitude. -/
def bump : ContDiffBump (0 : Vel) := ⟨1, 2, by norm_num, by norm_num⟩

/-- Contraction factor in the argument of the unit bump. -/
def rate (r : Radius) : ℝ := (r.val ^ 2)⁻¹

/-- Positive contraction factor. -/
theorem rate_pos (r : Radius) : 0 < rate r := inv_pos.mpr (pow_pos (radius_pos r) _)

/-- The argument is contracted, never expanded. -/
theorem rate_le_one (r : Radius) : rate r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ r.property)

/-- Static thermal coefficient. -/
def cutoff (r : Radius) (x : Vel) : ℝ := bump (rate r • x)

/-- The cutoff has unit value at the observation point. -/
theorem cutoff_zero (r : Radius) : cutoff r 0 = 1 := by
  rw [cutoff, smul_zero]
  exact bump.one_of_mem_closedBall (by simp [bump])

/-- The cutoff is bounded by one. -/
theorem cutoff_abs (r : Radius) (x : Vel) : |cutoff r x| ≤ 1 := by
  rw [cutoff, abs_of_nonneg bump.nonneg]
  exact bump.le_one

/-- Smoothness of the dilated cutoff. -/
theorem cutoff_smooth (r : Radius) : ContDiff ℝ ∞ (cutoff r) :=
  bump.contDiff.comp (contDiff_id.const_smul _)

/-- For each fixed radius the cutoff has compact support. -/
theorem cutoff_compact (r : Radius) : HasCompactSupport (cutoff r) :=
  bump.hasCompactSupport.comp_smul (rate_pos r).ne'

/-- The scaled derivative whose estimates are uniform in the large radius. -/
def scaledCut (l : List Idx) (r : Radius) : Scalar :=
  fun _ x => r.val * xDeriv l (cutoff r) x

private theorem scaledCut_smooth (l : List Idx) (r : Radius) (t : ℝ) :
    ContDiff ℝ ∞ (scaledCut l r t) :=
  contDiff_const.mul (smooth_xDeriv (cutoff_smooth r) l)

private theorem scaledCut_derivative (l m : List Idx) (r : Radius) (t : ℝ) :
    xDeriv m (scaledCut l r t) = fun x =>
      (r.val * rate r ^ (m ++ l).length) * xDeriv (m ++ l) bump (rate r • x) := by
  unfold scaledCut
  rw [coordinate_scale (smooth_xDeriv (cutoff_smooth r) l), ← xDeriv_append]
  have h := xDeriv_scale bump.contDiff (m ++ l) 1 (rate r)
  simp only [one_mul] at h
  unfold cutoff
  rw [h]
  funext x
  ring

private theorem scale_factor_le (r : Radius) {k : ℕ} (hk : 1 ≤ k) :
    r.val * rate r ^ k ≤ 1 := by
  have hr := radius_pos r
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (rate_pos r).le (rate_le_one r) hk) hr.le).trans ?_
  rw [pow_one, rate, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith only [r.property]

private theorem square_factor_le (r : Radius) {k : ℕ} (hk : 2 ≤ k) :
    (r.val * rate r ^ k) ^ 2 * (rate r ^ 3)⁻¹ ≤ 1 := by
  have hr := radius_pos r
  have hp := rate_pos r
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le (rate_le_one r) hk) hr.le) 2)
    (by positivity : 0 ≤ (rate r ^ 3)⁻¹)).trans ?_
  unfold rate
  field_simp
  exact le_rfl

/-- One spatial derivative suffices for uniform supremum bounds at all orders. -/
theorem cutoff_multiplier (S : ℝ) {l : List Idx} (hl : 1 ≤ l.length) :
    Multiplier S (scaledCut l) where
  smooth r t _ := scaledCut_smooth l r t
  bound m := by
    obtain ⟨B, hB, hb, _⟩ := cutoff_bounds bump.contDiff bump.hasCompactSupport (m ++ l)
    constructor
    · intro r
      exact ((smooth_xDeriv (scaledCut_smooth l r 0) m).continuous.comp
        continuous_snd).continuousOn
    · refine ⟨B, hB, fun r t _ x => ?_⟩
      have hr := radius_pos r
      have hp := rate_pos r
      rw [spatialJet, scaledCut_derivative, abs_mul, abs_of_nonneg
        (by positivity : 0 ≤ r.val * rate r ^ (m ++ l).length)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (scale_factor_le r (by simpa only [List.length_append] using
          (hl.trans (Nat.le_add_left l.length m.length))))).trans (hb _)

/-- The scaled thermal gradient is a family of bounded multipliers. -/
theorem cutoff_gradient (S : ℝ) (i : Idx) : Multiplier S (scaledCut [i]) :=
  cutoff_multiplier S (by simp)

/-- Two spatial derivatives also yield uniform square integrability at all orders. -/
theorem cutoff_hessian (S : ℝ) (i j : Idx) : Spatial S (scaledCut [j,i]) := by
  have hm : Multiplier S (scaledCut [j,i]) := cutoff_multiplier S (by simp)
  refine ⟨hm.smooth, fun m => ⟨hm.bound m, ?_⟩⟩
  obtain ⟨B, hB, _, hb⟩ := cutoff_bounds bump.contDiff bump.hasCompactSupport (m ++ [j,i])
  refine ⟨B, hB, fun r t ht => ?_⟩
  have hp := rate_pos r
  have he := scaledCut_derivative [j,i] m r t
  refine ⟨(smooth_xDeriv (hm.smooth r t ht) m).continuous.measurable, ?_, ?_⟩
  · unfold spatialJet
    simp_rw [he, mul_pow]
    exact (hb.int.comp_smul hp.ne').const_mul _
  · unfold spatialJet
    simp_rw [he, mul_pow]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
      (fun x => xDeriv (m ++ [j,i]) bump x ^ 2) (rate r) (hR := hp.le),
      show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul]
    rw [← mul_assoc]
    refine (mul_le_of_le_one_left (integral_nonneg (fun _ => sq_nonneg _)) ?_).trans hb.le
    simpa only [mul_pow] using square_factor_le r
      (k := (m ++ [j,i]).length) (by simp)

end BoltzmannBlowup.Fluid.Expansion
