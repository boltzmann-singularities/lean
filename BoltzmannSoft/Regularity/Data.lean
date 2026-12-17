module

public import BoltzmannSoft.Regularity.Weights
public import BoltzmannSoft.Data.Chain
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed phase differences of the datum

For §2.4, `InitialChain.datum_chain_uniform` controls the derivatives of
`eq:datum` (1.2) in the weights of `eq:product` (2.8). The mean value theorem
then bounds every mixed increment. The main results are `datum_op_norm`
and `datum_diff`.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff

namespace BoltzmannSoft.Regular

/-- The product of the increment norms is nonnegative. -/
theorem prod_nonneg (l : List Phase) : 0 ≤ (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons h l ih => simpa only [List.map_cons, List.prod_cons] using mul_nonneg (norm_nonneg h) ih

/-- Finite differences preserve smoothness. -/
theorem diff_smooth {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (l : List Phase) :
    ContDiff ℝ ∞ (diff F l) := by
  induction l with
  | nil => exact hF
  | cons h l ih => exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

/-- Control a mixed difference by the highest derivative on the ball
containing every intermediate translation. -/
theorem mixed_mvt {F : Phase → ℝ} (hF : ContDiff ℝ ∞ F) (l : List Phase)
    (hl : ∀ h ∈ l, ‖h‖ ≤ 1) (z : Phase) (j : ℕ) {M : ℝ}
    (hM : ∀ w ∈ closedBall z (l.length : ℝ),
      ‖iteratedFDeriv ℝ (j + l.length) F w‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (diff F l) z‖ ≤ M * (l.map norm).prod := by
  induction l generalizing z j with
  | nil => simpa only [diff, List.length_nil, Nat.add_zero, List.map_nil, List.prod_nil, mul_one] using
             hM z (mem_closedBall_self (by simp))
  | cons h l ih =>
    have hd := diff_smooth hF l
    have hd' : ContDiff ℝ j (fun p => diff F l (p + h)) :=
      (hd.comp (contDiff_id.add contDiff_const)).of_le (by simp)
    have hb (w : Phase) (hw : w ∈ closedBall z 1) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j (diff F l)) w‖ ≤ M * (l.map norm).prod := by
      rw [norm_fderiv_iteratedFDeriv]
      apply ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      intro y hy
      rw [show j + 1 + l.length = j + (h :: l).length by rw [List.length_cons]; omega]
      apply hM
      simp only [mem_closedBall, List.length_cons, Nat.cast_add, Nat.cast_one] at hy hw ⊢
      exact (dist_triangle y w z).trans (add_le_add hy hw)
    have hm := (convex_closedBall z (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := j) (mod_cast ENat.natCast_lt_top j) hd x)
      hb (mem_closedBall_self zero_le_one)
      (show z + h ∈ closedBall z 1 by
        simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hl h (List.mem_cons_self ..))
    change ‖iteratedFDeriv ℝ j ((fun p => diff F l (p + h)) - diff F l) z‖ ≤ _
    rw [iteratedFDeriv_sub hd' (hd.of_le (by simp)), Pi.sub_apply, iteratedFDeriv_comp_add_right]
    simp only [List.map_cons, List.prod_cons, add_sub_cancel_left] at hm ⊢
    exact hm.trans_eq (by ring)

/-- Derivatives of the initial density at every order satisfy the
transported estimate at Gaussian rate one, with a single constant
for all exponents and amplitudes. -/
theorem datum_op_norm_uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum k d p.1 p.2) z‖ ≤ C * |d| * Z k j 1 z := by
  obtain ⟨C,hC,h⟩ := InitialChain.datum_chain_uniform j
  refine ⟨C,hC,fun k d z => (h k d z).trans ?_⟩
  have hp := profile_pos k z.2
  have hw : 0 < width k z.2 := radial_pos k (bracket_pos z.2)
  have he : Real.exp (-((1 + width k z.2 ^ 2 / 2) * ‖z.1 + z.2‖ ^ 2)) ≤
      Real.exp (-(1:ℝ) * ‖Y z‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    unfold Y
    nlinarith only [mul_nonneg (sq_nonneg (width k z.2)) (sq_nonneg ‖z.1 + z.2‖)]
  unfold Z orderWeight
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hw.le (width_le_radial k z) j) (by positivity)) he
      (Real.exp_pos _).le (by have := radial_pos k (paperRadius_pos z); positivity)

/-- The Gaussian estimate with the amplitude included in the bound. -/
theorem datum_op_norm (k : Kernel) (d : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : Phase => datum k d p.1 p.2) z‖ ≤ C * Z k j 1 z := by
  obtain ⟨C,hC,h⟩ := datum_op_norm_uniform j
  exact ⟨C * |d|,by positivity,h k d⟩

/-- The order-j mixed difference of the datum costs the product of the
step sizes and has the corresponding weight, uniformly in the steps. -/
theorem datum_diff (k : Kernel) (d : ℝ) (j : ℕ) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List Phase, l.length = j →
      (∀ h ∈ l, ‖h‖ ≤ 1) → ∀ z,
      |diff (fun p => datum k d p.1 p.2) l z| ≤ C * (l.map norm).prod * Z k j c z := by
  obtain ⟨A, hA, ha⟩ := datum_op_norm k d j
  obtain ⟨B, hB, hb⟩ := Z_shift k j (Nat.cast_nonneg j) hc hc' le_rfl
  refine ⟨A * B, by positivity, fun l hl hh z => ?_⟩
  let F := fun p : Phase => datum k d p.1 p.2
  have hm (w : Phase) (hw : w ∈ closedBall z (l.length : ℝ)) :
      ‖iteratedFDeriv ℝ (0 + l.length) F w‖ ≤ A * (B * Z k j c z) := by
    rw [zero_add, hl]
    refine (ha w).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have h₁ : ‖w - z‖ ≤ (j : ℝ) := by rwa [mem_closedBall, dist_eq_norm, hl] at hw
    simpa only [add_sub_cancel] using hb z (w - z) h₁
  have h := mixed_mvt (datum_smooth k d) l hh z 0 hm
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end BoltzmannSoft.Regular
