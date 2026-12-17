module

public import Landau.Sobolev.Phase

/-!
# Classical H² derivatives as square-integrable functions

Section 4.1, Theorem 1 (`theo:main`). We realise the ordinary first and
second directional derivatives in complex L² on Euclidean phase space.
The bounds use the Fréchet operator norms in the manuscript estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped SchwartzMap LineDeriv ContDiff

namespace Landau

namespace Sobolev

/-- First derivative on the direction induced by a Euclidean vector. -/
def first (F : Phase → ℝ) (m : HilbertPhase) (q : Phase) : ℝ :=
  fderiv ℝ F q m.ofLp

/-- The corresponding diagonal second derivative. -/
def second (F : Phase → ℝ) (m : HilbertPhase) (q : Phase) : ℝ :=
  fderiv ℝ (fderiv ℝ F) q m.ofLp m.ofLp

/-- The operator norm dominates the first derivative on a Euclidean unit vector. -/
theorem abs_first_le (F : Phase → ℝ) {m : HilbertPhase} (hm : ‖m‖ ≤ 1) (q : Phase) :
    |first F m q| ≤ ‖iteratedFDeriv ℝ 1 F q‖ := by
  rw [norm_iteratedFDeriv_one, first, ← Real.norm_eq_abs]
  exact ((fderiv ℝ F q).le_opNorm _).trans (mul_le_of_le_one_right
    (norm_nonneg _) ((norm_ofLp_le m).trans hm))

/-- The analogous estimate for the diagonal second derivative. -/
theorem abs_second_le (F : Phase → ℝ) {m : HilbertPhase} (hm : ‖m‖ ≤ 1) (q : Phase) :
    |second F m q| ≤ ‖iteratedFDeriv ℝ 2 F q‖ := by
  have hm' := (norm_ofLp_le m).trans hm
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, second,
    ← Real.norm_eq_abs]
  refine ((fderiv ℝ (fderiv ℝ F) q m.ofLp).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) hm').trans ?_
  exact ((fderiv ℝ (fderiv ℝ F) q).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hm')

end Sobolev

namespace ClassicalH2
open Sobolev

variable {F G : Phase → ℝ} (hF : ClassicalH2 F)
include hF

/-- Embedding the classical derivative of any admitted order in L². -/
theorem memLp_derivative {j : ℕ} (hj : j ≤ 2) :
    MemLp (iteratedFDeriv ℝ j F) 2 (volume.prod volume) := by
  have hc := (hF.regular.of_le (m := (j : ℕ∞ω)) (by exact_mod_cast hj)).continuous_iteratedFDeriv'
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr (hF.integrable j hj)

/-- Classical H² functions are closed under subtraction. -/
theorem sub (hG : ClassicalH2 G) : ClassicalH2 (F - G) := by
  refine ⟨hF.regular.sub hG.regular, fun j hj => ?_⟩
  have h := (hF.memLp_derivative hj).sub (hG.memLp_derivative hj)
  rw [iteratedFDeriv_sub (hF.regular.of_le (by exact_mod_cast hj))
    (hG.regular.of_le (by exact_mod_cast hj))]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

/-- A scalar field controlled by any of the derivative norms gives
a square-integrable lift. -/
theorem memLp_lift_of_le {j : ℕ} (hj : j ≤ 2) (hc : Continuous G)
    (h : ∀ q, |G q| ≤ ‖iteratedFDeriv ℝ j F q‖) :
    MemLp (complexLift G) 2 := by
  have hg : Continuous (complexLift G) := Complex.continuous_ofReal.comp (hc.comp toPhase.continuous)
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr ?_
  have hi := phase_measurePreserving.integrable_comp_of_integrable (hF.integrable j hj)
  refine hi.mono' (hg.norm.pow 2).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), complexLift_norm]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _) _

/-- The L² norm of a lift is bounded by the same derivative component. -/
theorem norm_lift_of_le {j : ℕ} (hj : j ≤ 2) (hm : MemLp (complexLift G) 2)
    (h : ∀ q, |G q| ≤ ‖iteratedFDeriv ℝ j F q‖) :
    ‖hm.toLp (complexLift G)‖ ≤ derivativeL2 j F := by
  rw [norm_toL2, derivativeL2, ← integral_phase]
  refine Real.sqrt_le_sqrt (integral_mono
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (phase_measurePreserving.integrable_comp_of_integrable (hF.integrable j hj)) ?_)
  intro q
  simp only [complexLift_norm]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _) _

/-- Membership of the function itself in complex L² on Euclidean phase space. -/
theorem memLp_lift : MemLp (complexLift F) 2 :=
  hF.memLp_lift_of_le (Nat.zero_le _) hF.regular.continuous fun q => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]

/-- Differentiability of the scalar first derivative in a fixed direction. -/
theorem first_differentiable (m : HilbertPhase) : Differentiable ℝ (first F m) :=
  ((hF.regular.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := m.ofLp))).differentiable one_ne_zero

/-- Differentiating in the same direction twice evaluates the Hessian. -/
theorem fderiv_first (m : HilbertPhase) (q : Phase) :
    fderiv ℝ (first F m) q m.ofLp = second F m q := by
  have hd := (hF.regular.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  unfold first second
  rw [fderiv_clm_apply hd (differentiableAt_const m.ofLp)]
  simp

/-- Continuity of the scalar second derivative. -/
theorem second_continuous (m : HilbertPhase) : Continuous (second F m) :=
  (((hF.regular.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const

/-- A directional first derivative in the unit ball belongs to L². -/
theorem memLp_first {m : HilbertPhase} (hm : ‖m‖ ≤ 1) : MemLp (complexLift (first F m)) 2 :=
  hF.memLp_lift_of_le (by decide : 1 ≤ 2) (hF.first_differentiable m).continuous
    (abs_first_le F hm)

/-- The diagonal second derivative in the unit ball belongs to L². -/
theorem memLp_second {m : HilbertPhase} (hm : ‖m‖ ≤ 1) : MemLp (complexLift (second F m)) 2 :=
  hF.memLp_lift_of_le le_rfl (hF.second_continuous m) (abs_second_le F hm)

/-- Integration by parts identifies the unscaled second derivative on
Euclidean phase space with the classical diagonal derivative. -/
theorem distribution_second {m : HilbertPhase} (hm : ‖m‖ ≤ 1) :
    ∂_{m} (∂_{m} (hF.memLp_lift.toLp (complexLift F) : 𝓢'(HilbertPhase, ℂ))) =
      ((hF.memLp_second hm).toLp (complexLift (second F m)) : 𝓢'(HilbertPhase, ℂ)) := by
  have hd := hF.regular.differentiable (by norm_num)
  rw [lineDeriv_distribution m hF.memLp_lift (hF.memLp_first hm)
    (complexLift_differentiable hd) (fun q => fderiv_complexLift hd q m)]
  refine lineDeriv_distribution m _ _ (complexLift_differentiable (hF.first_differentiable m)) ?_
  intro q
  rw [fderiv_complexLift (hF.first_differentiable m), hF.fderiv_first]
  rfl

end ClassicalH2
end Landau
