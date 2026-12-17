module

public import Landau.Data.WeightAlgebra
public import Landau.Operators

/-!
# The scaling vector field on derivatives of the logarithmic bracket

In §2, before (2.2) (`eq:weight`), each ordinary derivative in z
costs one inverse bracket while an application of z · ∇ preserves
the decay. Write p = z/⟨z⟩. The coefficient left after extracting
the inverse brackets is a smooth function on the closed unit ball.
This gives all orders by an exact differentiation rule.
-/

@[expose] public section
noncomputable section

open Real Set Metric
open scoped RealInnerProductSpace ContDiff

namespace Landau.LogBracket

/-- The radial Euler vector field on scalar functions of a three-vector. -/
def euler (f : Vel → ℝ) (z : Vel) : ℝ := lineDeriv ℝ f z z

private def r (z : Vel) : ℝ := (bracket z)⁻¹
private def p (z : Vel) : Vel := r z • z

private theorem line (z v : Vel) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z

private theorem bracket_line (z v : Vel) :
    HasDerivAt (fun t : ℝ => bracket (z + t • v)) ⟪p z, v⟫ 0 := by
  have h := ((line z v).norm_sq.const_add (1 : ℝ)).sqrt (by positivity)
  simp only [zero_smul, add_zero] at h
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_eq_inv_mul] at h
  rw [p, real_inner_smul_left, r]
  exact h

private theorem r_line (z v : Vel) :
    HasDerivAt (fun t : ℝ => r (z + t • v)) (-⟪p z, v⟫ * (r z)^2) 0 := by
  have h := (bracket_line z v).fun_inv (bracket_pos _).ne'
  simpa only [zero_smul, add_zero, div_eq_mul_inv, ← inv_pow, r] using h

private theorem p_line (z v : Vel) :
    HasDerivAt (fun t : ℝ => p (z + t • v)) (r z • (v - ⟪p z, v⟫ • p z)) 0 := by
  have h := (r_line z v).fun_smul (line z v)
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  rw [p, smul_sub, smul_smul, smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg]
  congr 2
  ring

/-- A coefficient depending smoothly on the compactified argument. -/
private def Form (l : ℕ) (f : Vel → ℝ) : Prop :=
  ∃ F : Vel → ℝ, ContDiff ℝ ∞ F ∧ ∀ z, f z = (r z)^l * F (p z)

private def coefficient (l : ℕ) (F : Vel → ℝ) (w v : Vel) : ℝ :=
  fderiv ℝ F w (v - ⟪w,v⟫ • w) - l * ⟪w,v⟫ * F w

private theorem coeff_smooth (l : ℕ) {F : Vel → ℝ} (hF : ContDiff ℝ ∞ F)
    {v : Vel → Vel} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun w => coefficient l F w (v w)) := by
  have hi := (contDiff_id (𝕜 := ℝ)).inner ℝ hv
  exact ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (hv.sub (hi.smul contDiff_id))).sub ((contDiff_const.mul hi).mul hF)

private theorem power_line (z v : Vel) (l : ℕ) :
    HasDerivAt (fun t : ℝ => (r (z + t • v))^l)
      (-l * ⟪p z, v⟫ * (r z)^(l+1)) 0 := by
  cases l with
  | zero => simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul]; exact hasDerivAt_const _ _
  | succ l =>
    have h := (r_line z v).pow (l+1)
    simp only [zero_smul, add_zero, Nat.add_sub_cancel] at h
    refine h.congr_deriv ?_
    rw [pow_succ, pow_succ]
    ring

private theorem diff {l : ℕ} {F : Vel → ℝ} (hF : ContDiff ℝ ∞ F) (z v : Vel) :
    lineDeriv ℝ (fun x => (r x)^l * F (p x)) z v =
      (r z)^(l+1) * coefficient l F (p z) v := by
  have hh := (hF.differentiable (by simp) (p z)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (p_line z v) (by simp)
  have h := (power_line z v l).mul hh
  simp only [Function.comp_apply, zero_smul, add_zero, map_smul, smul_eq_mul] at h
  refine h.deriv.trans ?_
  simp only [coefficient, pow_succ]
  ring

private theorem Form.derivative {l : ℕ} {f : Vel → ℝ} (h : Form l f) (v : Vel) :
    Form (l+1) (fun z => lineDeriv ℝ f z v) := by
  obtain ⟨F,hF,h⟩ := h
  rw [show f = _ from funext h]
  exact ⟨_, coeff_smooth l hF (contDiff_const (c := v)), fun z => diff hF z v⟩

private theorem Form.euler {l : ℕ} {f : Vel → ℝ} (h : Form l f) :
    Form l (LogBracket.euler f) := by
  obtain ⟨F,hF,h⟩ := h
  rw [show f = _ from funext h]
  refine ⟨_, coeff_smooth l hF contDiff_id, fun z => ?_⟩
  rw [LogBracket.euler, diff hF z z, pow_succ, mul_assoc]
  congr 1
  suffices ∀ w : Vel, r z * coefficient l F w z = coefficient l F w (r z • z) from this _
  intro w
  simp only [coefficient, real_inner_smul_right, mul_smul, ← smul_sub, map_smul, smul_eq_mul]
  ring

private theorem log_line (z v : Vel) :
    lineDeriv ℝ (fun y => Real.log (bracket y)) z v = r z * ⟪p z, v⟫ := by
  have h := (bracket_line z v).log (bracket_pos _).ne'
  refine h.deriv.trans ?_
  simp only [zero_smul, add_zero, div_eq_inv_mul, r]

private theorem log_succ {l : ℕ} (u : Fin (l+1) → Vel) (z : Vel) :
    iteratedFDeriv ℝ (l+1) (fun y => Real.log (bracket y)) z u =
      lineDeriv ℝ (fun x => iteratedFDeriv ℝ l (fun y => Real.log (bracket y)) x
        (Fin.tail u)) z (u 0) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l (fun y => Real.log (bracket y))) z :=
    ContDiff.differentiable_iteratedFDeriv (m := l) (n := ((l+1 : ℕ) : ℕ∞ω))
      (by exact_mod_cast Nat.lt_succ_self l)
      ((bracket_contDiff.log (fun y => (bracket_pos y).ne')).of_le (by simp)) z
  rw [hd.iteratedFDeriv_succ_apply_left',
    ← (hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv]

private theorem log_form {l : ℕ} (u : Fin (l+1) → Vel) :
    Form (l+1) (fun z => iteratedFDeriv ℝ (l+1) (fun y => Real.log (bracket y)) z u) := by
  induction l with
  | zero =>
    refine ⟨fun w => ⟪w,u 0⟫, contDiff_id.inner ℝ contDiff_const, fun z => ?_⟩
    simp only [log_succ, iteratedFDeriv_zero_apply, log_line, pow_succ, pow_zero, one_mul]
  | succ l ih =>
    simp_rw [log_succ (l := l+1)]
    exact (ih (Fin.tail u)).derivative (u 0)

private theorem Form.apply_iterate {l : ℕ} {f : Vel → ℝ} (h : Form l f) (i : ℕ) :
    Form l ((LogBracket.euler^[i]) f) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.euler

private theorem Form.bound {l : ℕ} {f : Vel → ℝ} (h : Form l f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C / bracket z ^ l := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Vel) 1).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hc (z : Vel) : |F (p z)| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine hC _ ?_
    rw [mem_closedBall, dist_zero_right, p, norm_smul, Real.norm_eq_abs, r, abs_of_pos
      (inv_pos.mpr (bracket_pos _)), inv_mul_le_iff₀ (bracket_pos _), mul_one]
    exact norm_le_bracket _
  refine ⟨C, (abs_nonneg _).trans (hc 0), fun z => ?_⟩
  rw [h, abs_mul, r, abs_of_nonneg (pow_nonneg (inv_pos.mpr (bracket_pos z)).le l),
    div_eq_inv_mul, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (hc z) (pow_nonneg (inv_pos.mpr (bracket_pos z)).le l)

/-- Applying any power of the radial vector field to any positive-order
derivative of log ⟨z⟩ preserves its decay. Directions may be arbitrary. -/
theorem euler_log_bound {l : ℕ} (u : Fin l → Vel) (i : ℕ) (hi : 0 < i+l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      |euler^[i] (fun x => iteratedFDeriv ℝ l (fun y => Real.log (bracket y)) x u) z| ≤
        C / bracket z ^ l := by
  cases l with
  | succ l => exact ((log_form u).apply_iterate i).bound
  | zero =>
    cases i with
    | zero => exact (lt_irrefl 0 hi).elim
    | succ i =>
      simp only [iteratedFDeriv_zero_apply, Function.iterate_succ_apply]
      have h : Form 0 (euler (fun y => Real.log (bracket y))) := by
        refine ⟨fun w => ⟪w,w⟫, contDiff_id.inner ℝ contDiff_id, fun z => ?_⟩
        simp only [euler, log_line, pow_zero, one_mul, p, real_inner_smul_right]
      exact (h.apply_iterate i).bound

/-- A single constant suffices for every coordinate word of length l,
including l = 0 provided at least one Euler derivative is taken. -/
theorem uniform_euler_log_bound (i l : ℕ) (hi : 0 < i+l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Fin l → Fin 3, ∀ z,
      |euler^[i] (fun x => iteratedFDeriv ℝ l (fun y => Real.log (bracket y)) x
        (basisVec ∘ I)) z| ≤ C / bracket z ^ l := by
  choose C hC hc using fun I : Fin l → Fin 3 => euler_log_bound (basisVec ∘ I) i hi
  refine ⟨∑ I, C I, Finset.sum_nonneg (fun i _ => hC i), fun I z => (hc I z).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ I))
    (pow_nonneg (bracket_pos _).le _)

end Landau.LogBracket
