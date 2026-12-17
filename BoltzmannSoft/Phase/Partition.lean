module

public import BoltzmannSoft.Regularity.Weights
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Smooth dyadic partition in velocity

Theorem 1 (`theo:main`), §2.4 after (2.8), `eq:product`. At
R = 2ⁿ we use a smooth cutoff in velocity, and
subtract the preceding cutoff. The resulting function `piece` has
support where R/2 ≤ V ≤ 3R. The theorems `piece_hasSum`, `overlap`
and `piece_derivative` give a partition of unity with at most three
overlapping shells and derivative constants independent of R.
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped ContDiff

namespace BoltzmannSoft.VelocityPartition

/-- The dyadic radius, starting at one. -/
def R (n : ℕ) : ℝ := 2 ^ n

/-- Every dyadic radius is at least one. -/
theorem R_one (n : ℕ) : 1 ≤ R n := one_le_pow₀ (by norm_num)

/-- Strict positivity of each radius. -/
theorem R_pos (n : ℕ) : 0 < R n := zero_lt_one.trans_le (R_one n)

/-- Successive radii double. -/
theorem R_succ (n : ℕ) : R (n+1) = R n * 2 := pow_succ _ _

/-- A shell whose radius is comparable to the velocity bracket. -/
def shell (n : ℕ) : Set Vel := {v | R n ≤ 2 * bracket v ∧ bracket v ≤ 3 * R n}

/-- The shell is closed, so it also contains the derivative supports. -/
theorem shell_closed (n : ℕ) : IsClosed (shell n) :=
  (isClosed_le continuous_const (continuous_const.mul bracket_contDiff.continuous)).inter
    (isClosed_le bracket_contDiff.continuous continuous_const)

/-- At most three shells in a finite set of indices contain a given
velocity, including endpoints of the shells. -/
theorem overlap {s : Finset ℕ} {v : Vel} (h : ∀ n ∈ s, v ∈ shell n) : s.card ≤ 3 := by
  by_cases hne : s.Nonempty
  · let m := s.min' hne
    have hm := (h m (s.min'_mem hne)).2
    have hsub : s ⊆ Finset.Icc m (m+2) := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨s.min'_le n hn, ?_⟩
      by_contra! hl
      have hg : R (m+3) ≤ R n := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [R_succ, R_succ, R_succ] at hg
      linarith only [hg, (h n hn).1, hm, R_pos m]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    decide

/-- A single compactly supported bump, equal to one on the closed unit ball. -/
def bump : ContDiffBump (0 : Vel) := ⟨1,2,by norm_num,by norm_num⟩

/-- Cutoff at radius R, vanishing outside the ball of radius 2R. -/
def cutoff (n : ℕ) (v : Vel) : ℝ := bump ((R n)⁻¹ • v)

/-- The scaled cutoff is smooth. -/
theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  bump.contDiff.comp (f := fun v : Vel => (R n)⁻¹ • v) (by fun_prop)

/-- Low velocities are retained with coefficient one. -/
theorem cutoff_eq_one {n : ℕ} {v : Vel} (hv : ‖v‖ ≤ R n) : cutoff n v = 1 := by
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (R_pos n).le)]
  exact (inv_mul_le_iff₀ (R_pos _)).mpr (by simpa [bump] using hv)

/-- The cutoff vanishes beyond twice the radius. -/
theorem cutoff_eq_zero {n : ℕ} {v : Vel} (hv : R (n+1) ≤ ‖v‖) : cutoff n v = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (R_pos n).le)]
  exact (le_inv_mul_iff₀ (R_pos _)).mpr (by simpa [bump, R_succ] using hv)

/-- The nonnegative partition function ψ_R in §2.4. -/
def piece : ℕ → Vel → ℝ
  | 0 => cutoff 0
  | n + 1 => cutoff (n+1) - cutoff n

/-- Smoothness of every partition function. -/
theorem piece_smooth (n : ℕ) : ContDiff ℝ ∞ (piece n) := by
  cases n with
  | zero => exact cutoff_smooth 0
  | succ n => exact (cutoff_smooth (n+1)).sub (cutoff_smooth n)

/-- The transition regions of two successive cutoffs are disjoint. -/
theorem piece_range (n : ℕ) (v : Vel) : piece n v ∈ Icc (0:ℝ) 1 := by
  have hc (i : ℕ) : cutoff i v ∈ Icc (0:ℝ) 1 := ⟨bump.nonneg, bump.le_one⟩
  cases n with
  | zero => exact hc 0
  | succ n =>
    rw [piece, Pi.sub_apply]
    refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ (hc n).1).trans (hc _).2⟩
    rcases le_total ‖v‖ (R (n+1)) with h|h
    · rw [cutoff_eq_one h]
      exact (hc _).2
    · rw [cutoff_eq_zero h]
      exact (hc _).1

/-- Each partition function is supported in the corresponding bracket shell. -/
theorem piece_support (n : ℕ) : tsupport (piece n) ⊆ shell n := by
  apply closure_minimal _ (shell_closed n)
  intro v hv
  change piece n v ≠ 0 at hv
  have hu : ‖v‖ < R (n+1) := by
    by_contra! h
    apply hv
    cases n with
    | zero => exact cutoff_eq_zero h
    | succ n =>
      rw [piece, Pi.sub_apply, cutoff_eq_zero h, cutoff_eq_zero (n := n) (le_trans ?_ h), sub_zero]
      rw [R_succ (n+1)]
      linarith only [R_pos (n+1)]
  have hl : R n ≤ 2 * bracket v := by
    cases n with
    | zero =>
      rw [R, pow_zero]
      linarith only [one_le_bracket v]
    | succ n =>
      have h : R n < ‖v‖ := by
        by_contra! h
        apply hv
        have h' : ‖v‖ ≤ R (n+1) := h.trans (by rw [R_succ]; linarith only [R_pos n])
        rw [piece, Pi.sub_apply, cutoff_eq_one h', cutoff_eq_one h, sub_self]
      rw [R_succ]
      linarith only [h,norm_le_bracket v]
  exact ⟨hl,by rw [R_succ] at hu; linarith only [R_one n,hu,Regular.bracket_le_norm v]⟩

/-- The same shell contains the derivatives of all orders. -/
theorem piece_derivative_zero (n j : ℕ) {v : Vel} (hv : v ∉ shell n) :
    iteratedFDeriv ℝ j (piece n) v = 0 := by
  by_contra h
  exact hv (piece_support n (support_iteratedFDeriv_subset (𝕜 := ℝ) j h))

/-- Finite partial sums are the low velocity cutoffs. -/
theorem piece_sum (N : ℕ) (v : Vel) :
    ∑ n ∈ Finset.range (N+1), piece n v = cutoff N v := by
  induction N with
  | zero => simp [piece]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, piece, Pi.sub_apply]
    ring

/-- The cutoffs form a locally finite partition of unity. -/
theorem piece_hasSum (v : Vel) : HasSum (fun n => piece n v) 1 := by
  obtain ⟨m,_,hu⟩ := exists_nat_pow_near (one_le_bracket v) (by norm_num : (1:ℝ) < 2)
  have h : ‖v‖ ≤ R (m+1) := (norm_le_bracket v).trans hu.le
  rw [← cutoff_eq_one h, ← piece_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  cases n with
  | zero => omega
  | succ n =>
    have hl : ‖v‖ ≤ R n := h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hu' : ‖v‖ ≤ R (n+1) := hl.trans (by rw [R_succ]; linarith only [R_pos n])
    rw [piece, Pi.sub_apply, cutoff_eq_one hu', cutoff_eq_one hl, sub_self]

private theorem cutoff_derivative (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n v, ‖iteratedFDeriv ℝ j (cutoff n) v‖ ≤ C / R n ^ j := by
  obtain ⟨C,hC,h⟩ := bump.hasCompactSupport.exists_bound_iteratedFDeriv bump.contDiff j
  refine ⟨C,hC,fun n v => ?_⟩
  have hb : ContDiff ℝ j (bump : Vel → ℝ) := (bump.contDiff (n := ⊤)).of_le (by simp)
  have hr := R_pos n
  unfold cutoff
  rw [iteratedFDeriv_comp_const_smul _ hb, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_pow, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (h j le_rfl _) (by positivity)

/-- Uniform bound on the j-th velocity derivative by Cⱼ R⁻ʲ. -/
theorem piece_derivative (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n v, ‖iteratedFDeriv ℝ j (piece n) v‖ ≤ C / R n ^ j := by
  obtain ⟨C,hC,h⟩ := cutoff_derivative j
  refine ⟨C + C * 2 ^ j,by positivity,fun n v => ?_⟩
  cases n with
  | zero =>
    exact (h 0 v).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (pow_nonneg (R_pos _).le _))
  | succ n =>
    rw [piece, iteratedFDeriv_sub ((cutoff_smooth _).of_le (by simp))
      ((cutoff_smooth _).of_le (by simp)), Pi.sub_apply]
    refine (norm_sub_le ..).trans ((add_le_add (h (n+1) v) (h n v)).trans_eq ?_)
    rw [R_succ, mul_pow, add_div]
    have := R_pos n
    field_simp

end BoltzmannSoft.VelocityPartition
