module

public import Landau.Conservation.Localization
public import Landau.Construction.Equation
public import Landau.Bernstein.Contraction

/-!
# Velocity decay for the solution of §3

Section 4.1, using (3.1) (`eq:norm`). We transfer the moving coordinate
estimates to the ordinary velocity derivatives in the physical variables.
The resulting statement `Controlled.slice` supplies all local regularity
and decay assumptions for the collision conservation proof.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau

open Conservation Bernstein

/-- The first velocity derivative through the moving coordinate change. -/
theorem physical_first {ε t : ℝ} {g : ℝ → Phase → ℝ} (hg : ContDiff ℝ ∞ (g t))
    (x v : Vel) (i : Fin 3) :
    first (physical ε g t x) i v =
      ε * fderiv ℝ (g t) (x + (1 - t) • v, v) (yDir (1 - t) i) := by
  have hl : HasFDerivAt (fun w : Vel => (x + (1 - t) • w, w)) (velocityLift (1 - t)) v := by
    simpa only [velocityLift_apply, Prod.mk_add_mk, zero_add] using
      ((velocityLift (1 - t)).hasFDerivAt (x := v)).const_add (x, (0 : Vel))
  have hi := (((hg.differentiable (by simp) _).hasFDerivAt).comp v hl).const_mul ε
  exact congrArg (fun A : Vel →L[ℝ] ℝ => A (basisVec i)) hi.fderiv

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The order zero inequality in (3.1) without the word notation. -/
theorem moving_value_le (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |g t q| ≤ C 0 * P q.1 q.2 := by
  simpa only [mixed_zero, wCount_empty, weight, pow_zero, mul_one] using
    hg.norm 0 t ht le_rfl Fin.elim0 q

/-- Physical first velocity derivative with one factor of λ. -/
theorem first_le (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) (i : Fin 3) :
    |first (physical ε g t x) i v| ≤
      2 * ε * C 1 * weight 1 (1 - t) (x + (1 - t) • v) v := by
  have hi := abs_yGrad_mixed_le (n := 0) Fin.elim0 (sub_nonneg.mpr ht.2.le)
    (hg.const_pos 1).le (hg.smooth _ ht) (hg.norm 1 t ht) (x + (1 - t) • v, v) i
  simp only [mixed_zero, yGrad_apply, wCount_empty, pWeight, weight, pow_zero, mul_one] at hi
  rw [physical_first (hg.smooth _ ht), abs_mul, abs_of_pos hg.pos]
  exact (mul_le_mul_of_nonneg_left hi hg.pos.le).trans_eq (by unfold weight; ring)

/-- Physical second velocity derivative with two factors of λ. -/
theorem second_le (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) (i j : Fin 3) :
    |second (physical ε g t x) i j v| ≤
      4 * ε * C 2 * weight 2 (1 - t) (x + (1 - t) • v) v := by
  have hi := abs_hessian_mixed_le (n := 0) Fin.elim0 (sub_nonneg.mpr ht.2.le)
    (hg.const_pos 2).le (hg.smooth _ ht) (hg.norm 2 t ht) (x + (1 - t) • v, v) i j
  simp only [mixed_zero, wCount_empty, pWeight, weight, pow_zero, mul_one] at hi
  rw [second, physical_hessian (hg.smooth _ ht), abs_mul, abs_of_pos hg.pos]
  exact (mul_le_mul_of_nonneg_left hi hg.pos.le).trans_eq (by unfold weight; ring)

/-- Smoothness and decay of each velocity slice, with position-dependent
constants allowed, as required for the integration by parts. -/
theorem slice (ht : t ∈ Ico (0 : ℝ) 1) (x : Vel) : Slice (physical ε g t x) := by
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hc : ContDiff ℝ ∞ (physical ε g t x) :=
    contDiff_const.mul (velocity_slice_smooth (hg.smooth _ ht) x (1 - t))
  have hd := hc.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hε := hg.pos
  refine ⟨hc, ?_, ?_, ?_⟩
  · refine WeightedDecay.of_weight (x := x) hs (Nat.zero_le 2)
      (mul_nonneg hε.le (hg.const_pos 0).le) hc.continuous fun v => ?_
    rw [physical, abs_mul, abs_of_pos hε, weight, pow_zero, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.moving_value_le ht _) hε.le
  · intro i
    have h := hg.const_pos 1
    exact WeightedDecay.of_weight hs (by decide : 1 ≤ 2)
      (by positivity : 0 ≤ 2 * ε * C 1)
      (hd.continuous.clm_apply continuous_const) (fun v => hg.first_le ht x v i)
  · intro i j
    have h := hg.const_pos 2
    exact WeightedDecay.of_weight hs le_rfl (by positivity : 0 ≤ 4 * ε * C 2)
      ((he.continuous.clm_apply continuous_const).clm_apply continuous_const)
      (fun v => hg.second_le ht x v i j)

end Controlled
end Landau
