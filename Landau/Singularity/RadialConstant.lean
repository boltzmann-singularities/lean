module

public import Landau.Conventions
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exact radial constant at the focus

In §4, equation `eq:k`, the radial Laplacian of the localisation
profile determines the coefficient in `eq:sing` and `eq:cusp`. We
take its continuous value also at zero. The integral on the half-line
is evaluated using the derivative of `u / (1 + u²)^(n+1)`; this gives
a reduction to the arctangent integral and at the same time justifies
all the integrations by parts on the unbounded interval.

* `psy_eq_laplacian` identifies the integrand away from zero.
* `integral_sixth` computes the sixth-power integral exactly.
* `integral_psy_eq_neg_k₀` is the final equality in `eq:k`.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Landau.Singularity

/-- Rational radial factors, indexed starting with the Cauchy kernel. -/
def tail (n : ℕ) (u : ℝ) : ℝ := ((1 + u ^ 2)⁻¹) ^ (n + 1)

/-- The scalar radial function φ associated with Φ. -/
def phi (u : ℝ) : ℝ := tail 4 u

/-- The smooth extension of Ψ from the punctured line to the whole line. -/
def psy (u : ℝ) : ℝ := 90 * tail 5 u - 120 * tail 6 u

/-- Radial description of the phase-space factor Φ. -/
theorem Phi_eq_phi (y : Vel) : Phi y = phi ‖y‖ := by
  simp [Phi, phi, tail, one_div]

/-- The Cauchy kernel and each of its positive powers are positive. -/
theorem tail_pos (n : ℕ) (u : ℝ) : 0 < tail n u := by
  unfold tail
  positivity

/-- Continuity of each radial power. -/
theorem continuous_tail (n : ℕ) : Continuous (tail n) := by
  exact (Continuous.inv₀ (by fun_prop : Continuous (fun u : ℝ => 1 + u ^ 2))
    (fun u => by positivity)).pow _

/-- The scalar profile is continuous even at zero. -/
theorem continuous_phi : Continuous phi := continuous_tail _

/-- The scalar Laplacian is continuous even at zero. -/
theorem continuous_psy : Continuous psy :=
  (continuous_const.mul (continuous_tail 5)).sub (continuous_const.mul (continuous_tail 6))

/-- Common Cauchy majorant for the rational factors. -/
theorem tail_le (n : ℕ) (u : ℝ) : tail n u ≤ (1 + u ^ 2)⁻¹ := by
  have hu : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
  apply pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hu) (Nat.succ_ne_zero _)

/-- The scalar profile is positive. -/
theorem phi_pos (u : ℝ) : 0 < phi u := tail_pos _ _

/-- The scalar profile is at most one. -/
theorem phi_le_one (u : ℝ) : phi u ≤ 1 :=
  (tail_le _ _).trans (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u]))

/-- A Cauchy bound for the absolute value of the radial Laplacian. -/
theorem abs_psy_le (u : ℝ) : |psy u| ≤ 210 * (1 + u ^ 2)⁻¹ := by
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos (by norm_num) (tail_pos 5 u)),
    abs_of_pos (mul_pos (by norm_num) (tail_pos 6 u))]
  linarith [tail_le 5 u, tail_le 6 u]

/-- Each positive power of the Cauchy kernel is integrable on the whole line. -/
theorem integrable_tail (n : ℕ) : Integrable (tail n) :=
  integrable_inv_one_add_sq.mono' (continuous_tail _).aestronglyMeasurable
    (.of_forall fun u => by rw [Real.norm_of_nonneg (tail_pos n u).le]; exact tail_le n u)

/-- The limiting Laplacian is absolutely integrable. -/
theorem integrable_psy : Integrable psy :=
  ((integrable_tail 5).const_mul 90).sub ((integrable_tail 6).const_mul 120)

private theorem tail_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (tail n) (-(2 * (n + 1 : ℝ)) * u * tail (n + 1) u) u := by
  have hd : HasDerivAt (fun x : ℝ => (1 + x ^ 2)⁻¹) (-(2 * u) / (1 + u ^ 2) ^ 2) u := by
    refine (((hasDerivAt_id' u).pow 2).const_add 1 |>.inv (by dsimp; positivity)).congr_deriv ?_
    norm_num
  refine (hd.pow (n + 1)).congr_deriv ?_
  simp only [tail, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ _ (n + 1), pow_succ _ n, div_eq_mul_inv, ← inv_pow _ 2]
  ring

/-- First radial derivative of φ. -/
theorem deriv_phi : deriv phi = fun u => -10 * u * tail 5 u := by
  funext u
  change deriv (tail 4) u = _
  rw [(tail_deriv 4 u).deriv]
  norm_num

private theorem mul_tail_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x => x * tail n x)
      (2 * (n + 1 : ℝ) * tail (n + 1) u - (2 * (n : ℝ) + 1) * tail n u) u := by
  have hmul : (1 + u ^ 2) * tail (n + 1) u = tail n u := by
    unfold tail
    rw [pow_succ _ (n + 1)]
    have hu : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp
  refine ((hasDerivAt_id' u).mul (tail_deriv n u)).congr_deriv ?_
  linear_combination -2 * ((n : ℝ) + 1) * hmul

/-- The formula in `eq:k` for the radial three-dimensional Laplacian. -/
theorem psy_eq_laplacian {u : ℝ} (hu : u ≠ 0) :
    psy u = deriv (deriv phi) u + 2 * deriv phi u / u := by
  have h : deriv phi = fun x => -10 * (x * tail 5 x) := by
    rw [deriv_phi]
    ext x
    ring
  rw [h, ((mul_tail_deriv 5 u).const_mul (-10)).deriv]
  norm_num [psy]
  field_simp
  ring

private theorem mul_tail_tendsto (n : ℕ) :
    Tendsto (fun u => u * tail n u) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with u hu
    exact (mul_pos hu (tail_pos n u)).le
  · filter_upwards [eventually_gt_atTop 0] with u hu
    refine (mul_le_mul_of_nonneg_left (tail_le n u) hu.le).trans ?_
    field_simp
    linarith

/-- Reduction of a half-line integral to the preceding power. -/
theorem tail_recurrence (n : ℕ) :
    2 * (n + 1 : ℝ) * (∫ u in Ioi (0 : ℝ), tail (n + 1) u) =
      (2 * (n : ℝ) + 1) * ∫ u in Ioi (0 : ℝ), tail n u := by
  have hi := ((integrable_tail (n + 1)).const_mul (2 * (n + 1 : ℝ))).integrableOn
    (s := Ioi (0 : ℝ))
  have hj := ((integrable_tail n).const_mul (2 * (n : ℝ) + 1)).integrableOn
    (s := Ioi (0 : ℝ))
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => mul_tail_deriv n x)
    (hi.sub hj) (mul_tail_tendsto n)
  simpa only [Pi.sub_apply, integral_sub hi hj, integral_const_mul, zero_mul, sub_zero,
    sub_eq_zero] using hh

/-- The Cauchy integral at exponent six in `eq:k`. -/
theorem integral_tail_five : (∫ u in Ioi (0 : ℝ), tail 5 u) = 63 * π / 512 := by
  have h0 : (∫ u in Ioi (0 : ℝ), tail 0 u) = π / 2 := by
    simp only [tail, zero_add, pow_one, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]
  have h1 := tail_recurrence 0
  have h2 := tail_recurrence 1
  have h3 := tail_recurrence 2
  have h4 := tail_recurrence 3
  have h5 := tail_recurrence 4
  norm_num at h1 h2 h3 h4 h5
  linarith

/-- Exact value in the original reciprocal-power notation of the paper. -/
theorem integral_sixth :
    (∫ u in Ioi (0 : ℝ), 1 / (1 + u ^ 2) ^ 6) = 63 * π / 512 := by
  simpa [tail, one_div] using integral_tail_five

/-- The integral of Ψ has no contribution from the second derivative of φ. -/
theorem integral_psy :
    (∫ u in Ioi (0 : ℝ), psy u) = -20 * ∫ u in Ioi (0 : ℝ), tail 5 u := by
  have h := tail_recurrence 5
  norm_num at h
  unfold psy
  rw [integral_sub ((integrable_tail 5).const_mul _).integrableOn
    ((integrable_tail 6).const_mul _).integrableOn, integral_const_mul, integral_const_mul]
  linarith

/-- Exact leading coefficient in `eq:k`, including the spherical normalisation. -/
theorem integral_psy_eq_neg_k₀ :
    4 * π / 3 * (∫ u in Ioi (0 : ℝ), psy u) = -k₀ := by
  rw [integral_psy, integral_tail_five, k₀]
  ring

end Landau.Singularity
