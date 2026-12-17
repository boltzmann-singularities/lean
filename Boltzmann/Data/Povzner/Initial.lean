module

public import Boltzmann.Data.Povzner.Uniform
public import Boltzmann.Data.Gaussian

/-!
# Initial moments and the explicit propagation bound

The Gaussian in the transported variable supplies arbitrary H moments of the
tilted datum `eq:data` (1.2). The optional velocity multiplier in the last
corollary supplies arbitrary velocity powers as well. The former bound is
independent of the velocity cutoff radius.

The initial estimates are `Regularised.initial_spatial` and
`Regularised.initial_velocity`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry

/-- Explicit free-data coefficient with an extra spatial moment. -/
def spatialCoeff (p : ℝ) (b : ℕ) : ℝ :=
  Real.exp (tilt p ^ 2 / 2 + (1 + (m p + b) ^ 2) / 2)

/-- Explicit velocity cutoff coefficient with an extra velocity moment. -/
def velocityCoeff (p R : ℝ) (b : ℕ) : ℝ :=
  Real.exp (((b : ℝ) * R) ^ 2 / 4) * freeBound p

/-- Every natural power of H can be inserted in the free envelope estimate. -/
theorem spatial_free {p ε : ℝ} (hp : 5 < p) (hε : 0 ≤ ε) (b : ℕ)
    (t : ℝ) (x v : Vel) :
    H t x v ^ b * free p ε t x v ≤ spatialCoeff p b * ε * W p t x v := by
  have hh : 0 < H t x v := bracket_pos _
  have hv := bracket_pos v
  have hm : 0 ≤ m p + b := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) b]
  apply (mul_le_mul_of_nonneg_left (free_upper p hε t x v) (pow_nonneg hh.le b)).trans
  rw [sub_eq_add_neg, ← neg_div, Real.exp_add]
  have hgauss := gaussian_le_bracket_rpow_neg hm (Y t x v)
  have hmul := mul_le_mul_of_nonneg_left hgauss
    (show 0 ≤ H t x v ^ b * (ε * bracket v ^ (-p) * Real.exp (tilt p ^ 2 / 2)) by positivity)
  have he : H t x v ^ b * H t x v ^ (-(m p + b)) = H t x v ^ (-m p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hh]
    congr 1
    ring
  rw [spatialCoeff, Real.exp_add, W, ← he, H] at *
  linarith only [hmul]

/-- The Gaussian velocity cutoff has all polynomial moments for fixed R. -/
theorem velocity_cutoff {R : ℝ} (hR : 0 < R) (b : ℕ) (v : Vel) :
    bracket v ^ b * Real.exp (-(bracket v ^ 2) / R ^ 2) ≤
      Real.exp (((b : ℝ) * R) ^ 2 / 4) := by
  have hv := bracket_pos v
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hv, ← Real.exp_add, Real.exp_le_exp]
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_self hv.le) (Nat.cast_nonneg (α := ℝ) b)
  apply le_trans (add_le_add hl le_rfl)
  field_simp
  linarith only [sq_nonneg ((b : ℝ) * R ^ 2 - 2 * bracket v)]

/-- The regularised free datum has arbitrarily many velocity moments. -/
theorem velocity_truncated {p ε R : ℝ} (hp : 5 < p) (hε : 0 < ε) (hR : 0 < R) (b : ℕ)
    (t : ℝ) (x v : Vel) :
    bracket v ^ b * truncated p ε R t x v ≤ velocityCoeff p R b * ε * W p t x v := by
  rw [truncated, ← mul_assoc]
  apply (mul_le_mul (velocity_cutoff hR b v) (free_le_W hp hε.le t x v)
    (free_pos p hε t x v).le (Real.exp_pos _).le).trans_eq
  unfold velocityCoeff
  ring

namespace Regularised

variable {p γ j A ε : ℝ} {ν : Measure ℝ} {f Q : Gas}
  (h : Regularised p γ j A ν f Q) (n : ℕ)

include h

/-- Conversion of a weighted pointwise initial bound to a finite moment. -/
theorem initial_moment (d : Mode) {D : ℝ}
    (hD : ∀ x v, d.test n 0 x v * f 0 x v ≤ D * ε * W p 0 x v) :
    IntegralBound (momentDensity f d n 0) (D * weightMass p * ε) volume := by
  have hs := h.initial
  have hi : IntegralBound (fun z : Vel × Vel => W p 0 z.1 z.2) (weightMass p) volume :=
    ⟨integrable_W (by linarith [hs.p_gt]) _, (integral_W _ _).le⟩
  have h₀ := h.density_nonneg d n (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2)
  have hm : Measurable (momentDensity f d n 0) :=
    (d.measurable_test n 0).mul hs.measurable
  have hD' : 0 ≤ D * ε := nonneg_of_mul_nonneg_left ((h₀ (0, 0)).trans (hD 0 0))
    (W_pos _ _ _ _)
  rw [mul_right_comm]
  exact (hi.const_mul hD').mono hm h₀ (fun z => hD z.1 z.2)

/-- Finite initial H moments for all profiles dominated by the analytic datum. -/
theorem initial_spatial (hε : 0 ≤ ε) (hi : ∀ x v, f 0 x v ≤ datum p ε x v) :
    IntegralBound (momentDensity f .spatial n 0)
      (spatialCoeff p (2 * n + 4) * weightMass p * ε) volume := by
  apply h.initial_moment n
  intro x v
  exact (mul_le_mul_of_nonneg_left (hi x v) (power_nonneg _ _ _ _)).trans
    (spatial_free h.initial.p_gt hε _ 0 x v)

/-- Finite initial V moments for all profiles dominated by the truncated datum. -/
theorem initial_velocity {R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hi : ∀ x v, f 0 x v ≤ truncated p ε R 0 x v) :
    IntegralBound (momentDensity f .velocity n 0)
      (velocityCoeff p R (2 * n + 4) * weightMass p * ε) volume := by
  apply h.initial_moment n
  intro x v
  rw [Mode.test_eq, Mode.weight_velocity]
  exact (mul_le_mul_of_nonneg_left (hi x v) (pow_nonneg (bracket_pos _).le _)).trans
    (velocity_truncated h.initial.p_gt hε hR _ 0 x v)

end Regularised
end Boltzmann.Povzner
