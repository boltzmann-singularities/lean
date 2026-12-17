module

public import Landau.Data.LocalG

/-!
# Commuting spatial derivatives past the physical velocity Hessian

Section 4.4, between (4.3) (`eq:Hj`) and (4.4) (`eq:fine`). In the
region sD ≤ 1, an extra Y factor may introduce a spatial derivative,
but its coefficient s cancels the increased growth. At spatial order
zero we use (3.1) directly. `Controlled.local_Y` combines the four terms
of the expansion of the Hessian for any unscaled derivative word.
-/

@[expose] public section
noncomputable section

open Set Landau.Bernstein

namespace Landau

/-- Removing the powers of s accompanying m extra spatial derivatives
in (4.1), once the original spatial order is positive. -/
theorem localGrowth_shift_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {v : Vel} (hv : s * D (bracket v) ≤ 1) :
    s ^ m * localGrowth (m + k) s v ≤ localGrowth k s v := by
  have hD := D_pos (bracket_pos v)
  have hm : (s * D (bracket v)) ^ m ≤ 1 :=
    pow_le_one₀ (mul_nonneg hs.le hD.le) hv
  have he : s ^ m * (s ^ (m + k - 1))⁻¹ = (s ^ (k - 1))⁻¹ := by
    rw [show m + k - 1 = m + (k - 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hs _).ne', one_mul]
  rw [localGrowth, ite_eq_right (by omega : m + k ≠ 0), localGrowth,
    ite_eq_right (by omega : k ≠ 0), mul_add, ← mul_assoc _ _ (Lambda s ^ 2), he,
    pow_add, ← mul_assoc, ← mul_pow]
  exact add_le_add_left (mul_le_of_le_one_left (pow_nonneg hD.le _) hm) _

/-- Each Hessian component consists of four terms after expanding Y = Z + W. -/
def localYConst (C : ℕ → ℝ) (n : ℕ) : ℝ := 4 * localGConst C (n + 2)

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Nonnegativity of the constant for the physical Hessian. -/
theorem localYConst_nonneg (hg : Controlled ε C g) (n : ℕ) : 0 ≤ localYConst C n :=
  mul_nonneg (by norm_num) (localGConst_nonneg hg _)

namespace Controlled

private theorem local_extra (hg : Controlled ε C g) {n : ℕ} (I : Word n)
    {m k : ℕ} (hm : m ≤ 2) (hI : wCount I = m + k)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hq : (1 - t) * D (bracket q.2) ≤ 1) :
    |(1 - t) ^ m * mixed I 1 (g t) q| ≤
      localGConst C n * P q.1 q.2 * localGrowth k (1 - t) q.2 := by
  have hs := sub_pos.mpr ht.2
  have hp := P_pos q.1 q.2
  by_cases hk : k = 0
  · subst k
    rw [Nat.add_zero] at hI
    rw [← hI, ← mixed_eq_pow, localGrowth, ite_eq_left rfl, mul_one]
    have hz : zeta q.1 q.2 ≤ D (bracket q.2) :=
      div_le_self (D_pos (bracket_pos _)).le (one_le_bracket _)
    have hl : lam (1 - t) q.1 q.2 ≤ 2 := by
      unfold lam
      linarith only [hq, mul_le_mul_of_nonneg_left hz hs.le]
    have hpow : lam (1 - t) q.1 q.2 ^ wCount I ≤ 4 := by
      rw [hI]
      exact (pow_le_pow_left₀ (zero_le_one.trans (one_le_lam hs.le _ _)) hl m).trans
        ((pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num))
    refine (hg.norm n t ht le_rfl I q).trans ?_
    rw [weight]
    calc
      _ ≤ C n * (P q.1 q.2 * 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hp.le) (hg.const_pos n).le
      _ = 4 * C n * P q.1 q.2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (four_mul_le_localGConst hg _) hp.le
  rw [abs_mul, abs_of_pos (pow_pos hs _)]
  refine (mul_le_mul_of_nonneg_left (hg.local_g I ht q) (pow_nonneg hs.le m)).trans ?_
  rw [hI, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (localGrowth_shift_le (by omega) m hs hq)
    (mul_nonneg (localGConst_nonneg hg _) hp.le)

private theorem local_pair (hg : Controlled ε C g) {n : ℕ} (I : Word n)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hq : (1 - t) * D (bracket q.2) ≤ 1)
    (d e : Direction) :
    |(1 - t) ^ (cost d + cost e) *
      fderiv ℝ (fderiv ℝ (mixed I 1 (g t))) q (dir 1 d) (dir 1 e)| ≤
        localGConst C (n + 2) * P q.1 q.2 * localGrowth (wCount I) (1 - t) q.2 := by
  have h := hg.local_extra (prepend d (prepend e I))
    (show cost d + cost e ≤ 2 from Nat.add_le_add (cost_le_one d) (cost_le_one e))
    (k := wCount I) (by rw [wCount_prepend, wCount_prepend, add_assoc]) ht q hq
  rw [mixed_cons d _ _ (hg.smooth t ht), mixed_cons e _ _ (hg.smooth t ht),
    directional_twice _ _ (mixed_smooth I 1 (hg.smooth t ht))] at h
  exact h

private theorem yDir_expand (s : ℝ) (i : Fin 3) :
    yDir s i = dir 1 (false,i) + s • dir 1 (true,i) := by
  ext <;> simp [dir, yDir]

/-- Bound for the mixed, unscaled derivatives of the velocity Hessian in
the region sD ≤ 1. The order of the unscaled word is arbitrary. -/
theorem local_Y (hg : Controlled ε C g) {n : ℕ} (I : Word n)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) (hq : (1 - t) * D (bracket q.2) ≤ 1)
    (i j : Fin 3) :
    |mixed I 1 (fun z => fderiv ℝ (fderiv ℝ (g t)) z
      (yDir (1 - t) i) (yDir (1 - t) j)) q| ≤
        localYConst C n * P q.1 q.2 * localGrowth (wCount I) (1 - t) q.2 := by
  have h₀₀ := hg.local_pair I ht q hq (false,i) (false,j)
  have h₀₁ := hg.local_pair I ht q hq (false,i) (true,j)
  have h₁₀ := hg.local_pair I ht q hq (true,i) (false,j)
  have h₁₁ := hg.local_pair I ht q hq (true,i) (true,j)
  simp only [cost, Bool.false_eq_true, ite_false, ite_true, zero_add, add_zero,
    pow_zero, one_mul, pow_one, pow_add] at h₀₀ h₀₁ h₁₀ h₁₁
  rw [mixed_hessian I 1 _ _ (hg.smooth t ht), yDir_expand, yDir_expand]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, mul_add, ← mul_assoc]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  refine (add_le_add (add_le_add h₀₀ h₁₀) (add_le_add h₀₁ h₁₁)).trans_eq ?_
  unfold localYConst
  ring

end Controlled
end Landau
