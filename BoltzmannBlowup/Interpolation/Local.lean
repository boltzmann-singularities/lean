module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Local interpolation on balls

Remark 3 (`rem:schwartz`), §2.9 (`sec:schwartz`), interpolates the
zeroth and order-`2n` bounds on a unit ball. We give a mean value
proof in real normed spaces. The one-step estimate `adjacent` controls
the derivative of order `j` by the function and the derivative of order
`j+1`. Iterating and balancing the radius gives `unit_ball`.
-/

@[expose] public section
noncomputable section

open Metric
open scoped ContDiff

namespace BoltzmannBlowup.Interpolation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}

private theorem first_derivative (hg : Differentiable ℝ g) {x : E} {r A B : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ y ∈ closedBall x (r/2), ‖g y‖ ≤ A * r)
    (hb : ∀ y ∈ closedBall x r, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ B) :
    ‖fderiv ℝ g x‖ ≤ 4 * A + B := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
  let y := x + (r/2) • u
  have ht : 0 < r/2 := by positivity
  have hy : ‖y - x‖ = r/2 := by
    rw [show y - x = (r/2) • u from add_sub_cancel_left .., norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, hu, mul_one]
  have hym : y ∈ closedBall x (r/2) := by rw [mem_closedBall, dist_eq_norm, hy]
  have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hg w) hb (mem_closedBall_self hr.le)
    (closedBall_subset_closedBall (by linarith only [hr] : r/2 ≤ r) hym)
  have hs := (norm_le_norm_add_norm_sub (g y - g x) (fderiv ℝ g x (y - x))).trans
    (add_le_add (norm_sub_le _ _) h)
  rw [hy, show y - x = (r/2) • u from add_sub_cancel_left .., map_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hs
  apply le_of_mul_le_mul_left _ ht
  linarith only [hs, ha y hym, ha x (mem_closedBall_self ht.le)]

private theorem oscillation (hg : ContDiff ℝ ∞ g) (j : ℕ) {x : E} {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B)
    (hb : ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ (j+1) g y‖ * r ≤ B) :
    ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ j g y - iteratedFDeriv ℝ j g x‖ ≤ B := by
  have hdiff := ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := j)
    (mod_cast ENat.natCast_lt_top j) hg
  have hbound (w : E) (hw : w ∈ closedBall x r) :
      ‖fderiv ℝ (iteratedFDeriv ℝ j g) w‖ ≤ B / r := by
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hr]
    exact hb w hw
  intro y hy
  have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hdiff w) hbound (mem_closedBall_self hr.le) hy
  rw [mem_closedBall, dist_eq_norm] at hy
  exact h.trans ((mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ B / r)).trans_eq
    (div_mul_cancel₀ B hr.ne'))

/-- On a ball of radius `r`, control the derivative of order `j` at the
centre in terms of the function and the next derivative. -/
theorem adjacent (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : E) (r A B : ℝ), 0 < r → 0 ≤ A → 0 ≤ B →
      (∀ y ∈ closedBall x r, ‖g y‖ ≤ A * r ^ j) →
      (∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ (j+1) g y‖ * r ≤ B) →
      ‖iteratedFDeriv ℝ j g x‖ ≤ C * (A + B) := by
  induction j with
  | zero =>
    refine ⟨1, le_rfl, fun x r A B hr _ hB ha _ => ?_⟩
    rw [norm_iteratedFDeriv_zero, one_mul]
    simpa only [pow_zero, mul_one] using
      (ha x (mem_closedBall_self hr.le)).trans (le_add_of_nonneg_right hB)
  | succ j ih =>
    obtain ⟨C, hC, ih⟩ := ih
    have hc : 0 < C := zero_lt_one.trans_le hC
    let K := 8 * C
    have hk : 0 < K := by unfold K; positivity
    refine ⟨8 * C * K ^ j + 3, by linarith only [show 0 < 8 * C * K ^ j by positivity],
      fun x r A B hr hA hB ha hb => ?_⟩
    let D := ‖iteratedFDeriv ℝ (j+1) g x‖
    have hd : 0 ≤ D := norm_nonneg _
    have ho := oscillation hg (j+1) hr hB hb
    -- Estimate the lower derivative throughout the inner half-ball,
    -- with a sufficiently small coefficient on D to absorb it below.
    have hlocal (y : E) (hy : y ∈ closedBall x (r/2)) :
        ‖iteratedFDeriv ℝ j g y‖ ≤ (C * K ^ j * A + (D + B)/8) * r := by
      have hs : r/K ≤ r/2 :=
        div_le_div_of_nonneg_left hr.le (by norm_num) (by unfold K; linarith only [hC])
      have hsub : closedBall y (r/K) ⊆ closedBall x r := by
        apply closedBall_subset_closedBall'
        rw [mem_closedBall] at hy
        linarith only [hs, hy]
      refine (ih y (r/K) (K ^ j * A * r) ((D+B) * (r/K))
        (by positivity) (by positivity) (by positivity) ?_ ?_).trans_eq ?_
      · intro w hw
        refine (ha w (hsub hw)).trans_eq ?_
        rw [div_pow, pow_succ]
        field_simp
      · intro w hw
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (norm_le_norm_add_norm_sub' _ _).trans
          (add_le_add le_rfl (ho w (hsub hw)))
      · unfold K
        field_simp
    have hdiff := ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := j)
      (mod_cast ENat.natCast_lt_top j) hg
    have hh := first_derivative hdiff hr (by positivity) hB hlocal (by
      intro y hy
      rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
        LinearIsometryEquiv.norm_map]
      exact ho y hy)
    rw [norm_fderiv_iteratedFDeriv] at hh
    unfold D at hh
    linarith only [hh, hA, show 0 ≤ C * K ^ j * B by positivity]

/-- When the function has size `M * r^(j+m)` and its derivative of
order `j+m` has size `M`, the order-`j` bound gains `m` powers of `r`. -/
theorem scaled (hg : ContDiff ℝ ∞ g) (j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ y ∈ closedBall x r, ‖g y‖ ≤ M * r ^ (j+m)) →
      (∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ (j+m) g y‖ ≤ M) →
      ‖iteratedFDeriv ℝ j g x‖ ≤ C * M * r ^ m := by
  induction m generalizing j with
  | zero =>
    refine ⟨1, zero_lt_one, fun x r M hr _ _ hb => ?_⟩
    simpa only [pow_zero, mul_one, one_mul, Nat.add_zero] using hb x (mem_closedBall_self hr.le)
  | succ m ih =>
    obtain ⟨C, hC, hc⟩ := adjacent hg j
    obtain ⟨D, hD, hd⟩ := ih (j+1)
    let K := (2 : ℝ) ^ (j+1+m)
    have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
    have hK := zero_lt_one.trans_le hk
    have hC' := zero_lt_one.trans_le hC
    refine ⟨C * (2 ^ j + D * K), by positivity, fun x r M hr hM ha hb => ?_⟩
    have hhalf : r/2 ≤ r := by linarith only [hr]
    refine (hc x (r/2) (2 ^ j * M * r ^ (m+1)) (D * K * M * r ^ (m+1))
      (by positivity) (by positivity) (by positivity) ?_ ?_).trans_eq (by ring)
    · intro y hy
      refine (ha y (closedBall_subset_closedBall hhalf hy)).trans_eq ?_
      rw [pow_add, div_pow]
      field_simp
    · intro y hy
      have hsub : closedBall y (r/2) ⊆ closedBall x r := by
        apply closedBall_subset_closedBall'
        rw [mem_closedBall] at hy
        linarith only [hy]
      have heq : j + (m + 1) = j + 1 + m := by omega
      rw [heq] at ha hb
      have hs := hd y (r/2) (K*M) (by positivity) (by positivity) (by
        intro w hw
        refine (ha w (hsub hw)).trans_eq ?_
        unfold K
        rw [div_pow]
        field_simp) (fun w hw => (hb w (hsub hw)).trans (le_mul_of_one_le_left hM hk))
      refine (mul_le_mul hs hhalf (by positivity) (by positivity)).trans ?_
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hhalf m
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
        (show 0 ≤ D * (K*M) by positivity)) hr.le).trans_eq (by ring)

/-- Interpolation on unit balls as in §2.9. The second bound also
includes the function itself to cover the case where the balancing
radius would exceed one. -/
theorem unit_ball (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E) (A B : ℝ), 0 < A → 0 < B →
      (∀ y ∈ closedBall x 1, ‖g y‖ ≤ A) →
      (∀ y ∈ closedBall x 1, ‖g y‖ ≤ B) →
      (∀ y ∈ closedBall x 1, ‖iteratedFDeriv ℝ (n+n) g y‖ ≤ B) →
      ‖iteratedFDeriv ℝ n g x‖ ^ 2 ≤ C * A * B := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, zero_lt_one, fun x A B hA _ ha hb _ => ?_⟩
    rw [norm_iteratedFDeriv_zero, one_mul, sq]
    exact mul_le_mul (ha x (mem_closedBall_self zero_le_one))
      (hb x (mem_closedBall_self zero_le_one)) (norm_nonneg _) hA.le
  obtain ⟨C, hC, hc⟩ := scaled hg n n
  refine ⟨C ^ 2, by positivity, fun x A B hA hB ha hb hd => ?_⟩
  let r := (min A B / B) ^ (((n + n : ℕ) : ℝ)⁻¹)
  have hpos : 0 < min A B / B := by positivity
  have hr : 0 < r := Real.rpow_pos_of_pos hpos _
  have hs : r ≤ 1 := Real.rpow_le_one hpos.le
    ((div_le_one hB).mpr (min_le_right A B)) (by positivity)
  have he : B * r ^ (n+n) = min A B := by
    unfold r
    rw [Real.rpow_inv_natCast_pow hpos.le (by omega : n+n ≠ 0), mul_div_cancel₀ _ hB.ne']
  have h := hc x r B hr hB.le (by
    intro y hy
    rw [he]
    have hy' := closedBall_subset_closedBall hs hy
    exact le_min (ha y hy') (hb y hy')) (fun y hy => hd y (closedBall_subset_closedBall hs hy))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  calc
    _ = C ^ 2 * (B * r ^ (n+n)) * B := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left A B) (sq_nonneg _)) hB.le

end BoltzmannBlowup.Interpolation
