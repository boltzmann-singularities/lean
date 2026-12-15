module

public import BoltzmannBlowup.Fluid.Current.Packet

/-!
# A weighted square estimate for the differentiated defect

In §6 (`eq:error`, `eq:match`) a single phase weight suffices for
both parts of the differentiated error. The dispersed term uses the
integrated moment of order 7/4 on one factor and its velocity tail on
the other. The result is `controlled_square`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Gain Perturb

variable {ε T t C : ℝ} {f g : Vel → Vel → ℝ}

private theorem dispersed_le (hg : ∀ x v, |g x v| ≤ C * tail v) (z : Phase) :
    square g z ≤ C * phaseWeight (7 / 4) g z := by
  have h := bracket_pos z.2
  rw [square, phaseWeight, ← sq_abs, sq]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hg z.1 z.2) (abs_nonneg _))
    (by positivity : 0 ≤ bracket z.2 ^ ((21 : ℝ) / 4))).trans ?_
  rw [← mul_assoc, mul_left_comm (bracket z.2 ^ ((21 : ℝ) / 4)), tail,
    ← Real.rpow_add h, mul_assoc C]
  norm_num

private theorem controlled_le (hg : ∀ x v, |g x v| ≤ C * tail v)
    (hf : ∀ x v, |f x v| ≤ |g x v| + C * narrow ε T order t x v)
    (z : Phase) :
    square f z ≤ 2 * C * phaseWeight (7 / 4) g z +
      2 * C ^ 2 * square (narrow ε T order t) z := by
  have hv := bracket_pos z.2
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf z.1 z.2) 2
  have hs : f z.1 z.2 ^ 2 ≤
      2 * (g z.1 z.2 ^ 2 + C ^ 2 * narrow ε T order t z.1 z.2 ^ 2) := by
    rw [sq_abs] at h
    nlinarith only [h, sq_nonneg (|g z.1 z.2| - C * narrow ε T order t z.1 z.2),
      sq_abs (g z.1 z.2)]
  refine (show square f z ≤ 2 * (square g z + C ^ 2 * square (narrow ε T order t) z) from
    (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ bracket z.2 ^ ((21 : ℝ) / 4))).trans_eq
        (by unfold square; ring)).trans ?_
  linarith only [dispersed_le hg z]

/-- The weighted phase square is bounded by one constant for the whole
family of controlled errors, irrespective of the time. -/
theorem controlled_square (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ ε T t f, Control ε T t f C →
      IntegralBound (volume.prod volume) (square f) D := by
  obtain ⟨P, hP, hp⟩ := packet_square
  refine ⟨2*C*C + 2*C^2*P, by positivity, fun ε T t f hf => ?_⟩
  obtain ⟨g, hg, he, h⟩ := hf
  have h₁ := hg.integralBound.const_mul (by positivity : 0 ≤ 2 * C)
  have h₂ := (hp ε T t).const_mul (by positivity : 0 ≤ 2 * C ^ 2)
  refine h₁.add_of_le h₂ ((Moments.phaseWeight_meas _ hg.measurable).const_mul _) ?_
  intro z
  rw [abs_of_nonneg (square_nonneg _ _)]
  exact (controlled_le he h z).trans (add_le_add (le_abs_self _) (le_abs_self _))

/-- The phase square is measurable for the classical spatial derivatives. -/
theorem dx_measurable {F : Gas} (hf : Slice F t) (i : Fin 3) :
    Measurable (Function.uncurry (Pulse.dx F i t)) := by
  have h : ContDiff ℝ ∞ (Function.uncurry
      (fun z : Phase => fun y => F t y z.2)) :=
    hf.phase.comp (show ContDiff ℝ ∞ (fun p : Phase × Vel => (p.2, p.1.2)) by fun_prop)
  exact ((h.fderiv (n := ∞) contDiff_fst (by simp)).continuous.clm_apply
    continuous_const).measurable

/-- Measurability of the error used for the phase square estimate. -/
theorem defect_measurable {F H : Gas} (hf : Slice F t) (hh : Slice H t)
    (ε T : ℝ) (i : Fin 3) : Measurable (Function.uncurry (defect ε T H F i t)) :=
  (dx_measurable hf i).sub ((dx_measurable hh i).const_mul _)

end BoltzmannBlowup.Fluid.Current
