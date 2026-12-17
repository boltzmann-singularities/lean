module

public import Landau.Coefficient.Finite
public import Landau.Coefficient.Product

/-!
# Coefficient estimates for the cutoff and uncut equations

In `eq:coeff` the square cutoff may vary through the family indexed by
positive integers. Its derivatives are uniform in that index. Multiplying
the coefficient by two further derivative weights now gives the rate of
`eq:rhs`, by `kernel_rate_le`. Each statement uses just the indicated
finite norm of the input.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau

/-- Estimate `eq:coeff` for every matrix entry, uniformly in the cutoff radius. -/
theorem cut_coefficient_estimate (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ s : ℝ, s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |mixed I s (fun p => cutMatrix (cutoff m) s h p i j) q| ≤
        C * N * lam s q.1 q.2 ^ wCount I * potential s q.1 q.2 := by
  obtain ⟨A, hA, hA'⟩ := cutoff_mixed_bound k
  obtain ⟨B, hB, hB'⟩ := coefficient_estimate k
  refine ⟨2 ^ k * (A * B), one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le hA hB), ?_⟩
  intro m hm s hs h hh N hN n hn I q i j
  have hl := one_le_lam hs.1.le q.1 q.2
  have hi := potential_nonneg s q.1 q.2
  have hf : Coefficient.WordBound n s q (lam s q.1 q.2) A (fun p => cutoff m p ^ 2) := by
    refine ⟨((cutoff_smooth m).pow 2).of_le (by simp), ?_⟩
    intro l hln J
    exact (hA' m hm (hln.trans hn) J s ⟨hs.1.le, hs.2⟩ q).2.trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hl))
  have hg : Coefficient.WordBound n s q (lam s q.1 q.2) (B * N * potential s q.1 q.2)
      (fun p => diffusion s h p i j) := by
    refine ⟨(diffusion_finite hs hh hN i j).of_le (by exact_mod_cast hn), ?_⟩
    intro l hln J
    exact (hB' s hs h hh N hN (hln.trans hn) J q i j).trans_eq (by ring)
  have ha := zero_le_one.trans hA
  have hb := zero_le_one.trans hB
  have hp := zero_le_one.trans hl
  have hn' := hN.nonneg
  refine (hf.mul_le hg I).trans ?_
  calc
    _ ≤ 2 ^ k * (A * (B * N * potential s q.1 q.2)) * lam s q.1 q.2 ^ wCount I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem one_le_kernelConstant : 1 ≤ kernelConstant := by
  unfold kernelConstant
  linarith [Real.two_le_pi, Kernel.logConstant_pos, Kernel.costConstant_pos]

private theorem with_rate {C N x s : ℝ} {y v : Vel} {j : ℕ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hC : 1 ≤ C) (hN : 0 ≤ N)
    (h : |x| ≤ C * N * lam s y v ^ j * potential s y v) :
    |x| * lam s y v ^ 2 ≤ (C * kernelConstant) * N * lam s y v ^ j * Rate s v := by
  have hp := zero_le_one.trans (one_le_lam hs.1.le y v)
  have hc := zero_le_one.trans hC
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (lam s y v))
  have h₂ := mul_le_mul_of_nonneg_left (kernel_rate_le hs y v)
    (by positivity : 0 ≤ C * N * lam s y v ^ j)
  linarith

/-- The uncut coefficient can pay for two more spatial derivatives in `eq:rhs`. -/
theorem coefficient_rate (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |mixed I s (fun p => diffusion s h p i j) q| * lam s q.1 q.2 ^ 2 ≤
        C * N * lam s q.1 q.2 ^ wCount I * Rate s q.2 := by
  obtain ⟨C, hC, hb⟩ := coefficient_estimate k
  refine ⟨C * kernelConstant, one_le_mul_of_one_le_of_one_le hC one_le_kernelConstant, ?_⟩
  intro s hs h hh N hN n hn I q i j
  exact with_rate hs hC hN.nonneg (hb s hs h hh N hN hn I q i j)

/-- The two-derivative rate for the cutoff coefficient, uniform in its radius. -/
theorem cut_coefficient_rate (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ s : ℝ, s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |mixed I s (fun p => cutMatrix (cutoff m) s h p i j) q| * lam s q.1 q.2 ^ 2 ≤
        C * N * lam s q.1 q.2 ^ wCount I * Rate s q.2 := by
  obtain ⟨C, hC, hb⟩ := cut_coefficient_estimate k
  refine ⟨C * kernelConstant, one_le_mul_of_one_le_of_one_le hC one_le_kernelConstant, ?_⟩
  intro m hm s hs h hh N hN n hn I q i j
  exact with_rate hs hC hN.nonneg (hb m hm s hs h hh N hN hn I q i j)

end Landau
