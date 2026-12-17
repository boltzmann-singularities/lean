module

public import Boltzmann.Limit.InitialAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Commuted free profile, including Gaussian truncations

Section 4, initial estimates for `eq:uniform`. The radial cutoff is
parameterised by its inverse radius. After any ordered word at time
one the result is the density times a single polynomial coefficient
independent of the amplitude. The formula follows by differentiating
along the field flow, including the dilation and rotation generators.

Equation (4.6) (`eq:uniform`). See `Initial.model_line` and `Initial.word_model`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set
open scoped ContDiff RealInnerProductSpace

/-- The free profile is smooth on all phase slices. -/
theorem free_phase_smooth (p ε t : ℝ) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => free p ε t z.1 z.2) := by
  have h := contDiff_omega_iff_analyticOnNhd.mpr (free_analytic p ε)
  have hi : ContDiff ℝ ω (fun z : Vel × Vel => (t, z)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hi).of_le le_top

/-- Free transport identity for the density in `eq:data`. -/
theorem free_line_eq (p ε t : ℝ) (y v : Vel) : free p ε t (y + t • v) v = free p ε 0 y v := by
  rw [free_eq_datum, add_sub_cancel_right]
  rfl

/-- Phase smoothness of every velocity truncation. -/
theorem truncated_phase_smooth (p ε R t : ℝ) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => truncated p ε R t z.1 z.2) := by
  have h := contDiff_omega_iff_analyticOnNhd.mpr (truncated_analytic p ε R)
  have hi : ContDiff ℝ ω (fun z : Vel × Vel => (t, z)) := contDiff_const.prodMk contDiff_id
  exact (h.comp hi).of_le le_top

/-- The cutoff depends only on velocity and so is constant along free lines. -/
theorem truncated_line_eq (p ε R t : ℝ) (y v : Vel) :
    truncated p ε R t (y + t • v) v = truncated p ε R 0 y v := by
  rw [truncated, truncated, free_line_eq]

namespace Initial

open Fast

/-- A unified profile with inverse cutoff radius `τ`. -/
def model (p ε τ : ℝ) : Gas := fun t x v =>
  Real.exp (-cutoffPower τ (x, v)) * free p ε t x v

/-- Zero inverse radius removes the cutoff. -/
@[simp] theorem model_zero (p ε : ℝ) : model p ε 0 = free p ε := by
  funext t x v
  simp [model, cutoffPower]

/-- Agreement with the truncated profile in §6. -/
theorem model_inv (p ε R : ℝ) : model p ε R⁻¹ = truncated p ε R := by
  funext t x v
  rw [model, cutoffPower, truncated, inv_pow, mul_comm (R ^ 2)⁻¹, ← div_eq_mul_inv, neg_div]

/-- Smoothness in phase for every value of the inverse radius. -/
theorem model_smooth (p ε τ t : ℝ) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => model p ε τ t z.1 z.2) := by
  have hv : ContDiff ℝ ∞ (fun z : Vel × Vel => bracket z.2) :=
    (bracket_contDiff.comp contDiff_snd).of_le le_top
  exact (((contDiff_const (c := τ ^ 2)).mul (hv.pow 2)).neg.exp).mul (free_phase_smooth p ε t)

/-- Exact transport for the unified profile. -/
theorem model_line (p ε τ t : ℝ) (y v : Vel) :
    model p ε τ t (y + t • v) v = model p ε τ 0 y v := by
  simp only [model, cutoffPower, free_line_eq]

private theorem model_at_one (p ε τ : ℝ) (z : Vel × Vel) :
    model p ε τ 1 z.1 z.2 = ε * Real.exp
      (-p * Real.log (bracket z.2) + Poly.exponent p τ z) := by
  simp only [model, free, Y, sub_self, zero_smul, add_zero, Poly.exponent,
    Real.rpow_def_of_pos (bracket_pos z.2)]
  rw [mul_comm (Real.log _) (-p), Real.exp_add (-p * _),
    sub_eq_add_neg _ (cutoffPower τ z), Real.exp_add _ (-cutoffPower τ z)]
  ring

private theorem model_derivative (p : ℝ) (Z : TransportField) :
    ∃ A : Factor, Poly A ∧ ∀ ε τ z, HasDerivAt
      (fun b => model p ε τ 1 (flow Z 1 b z).1 (flow Z 1 b z).2)
      (A τ z * model p ε τ 1 z.1 z.2) 0 := by
  obtain ⟨D, hD, hd⟩ := (Poly.exponent_mem p).differentiate Z
  refine ⟨_, ((Poly.scalar (-p)).mul (Poly.logSlope_mem Z)).add hD, ?_⟩
  intro ε τ z
  have hlog : HasDerivAt (fun b => Real.log (bracket (flow Z 1 b z).2))
      (Poly.logSlope Z z) 0 := by
    have hv := (bracket_pos z.2).ne'
    refine ((Poly.flow_bracket Z z).log (by simpa only [flow_zero] using hv)).congr_deriv ?_
    rw [flow_zero]
    field_simp
  simp only [model_at_one]
  refine (((hlog.const_mul (-p)).fun_add (hd τ z)).exp.const_mul ε).congr_deriv ?_
  rw [flow_zero]
  ring

/-- At any word order, the extra polynomial is independent of the amplitude
and lies in the same coefficient algebra. -/
theorem word_model (p : ℝ) (I : List TransportField) :
    ∃ A : Factor, Poly A ∧ ∀ ε τ z,
      word I (model p ε τ) 1 z.1 z.2 = A τ z * model p ε τ 1 z.1 z.2 := by
  induction I with
  | nil =>
    exact ⟨_, Poly.scalar 1, fun _ _ _ => (one_mul _).symm⟩
  | cons Z I ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨B, hB, hb⟩ := hA.differentiate Z
    obtain ⟨C, hC, hc⟩ := model_derivative p Z
    refine ⟨_, hB.add (hA.mul hC), ?_⟩
    intro ε τ z
    have h := hasDerivAt_pull Z 0 (word_contDiff (model_smooth p ε τ 1) I) z.1 z.2
    rw [pull_zero] at h
    simp only [pull, ha] at h
    exact (h.unique ((hb τ z).fun_mul (hc ε τ z))).trans (by rw [flow_zero]; ring)

end Initial

end Boltzmann
