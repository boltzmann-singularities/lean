module

public import Landau.Data.Weights
public import Landau.Singularity.Crude

/-!
# Unscaled derivatives of the transported profile

Sections 4.3–4.4, (4.1) (`eq:crude`). The bound for g − P and the
incoming derivative bound `initial_mixed_bound` give a common estimate
for g. Pure Z words retain the sharper time-independent estimate.
`Controlled.local_g` is valid on the full phase space, including the
region sD > 1.
-/

@[expose] public section
noncomputable section

open Set

namespace Landau

/-- Growth of a derivative with k unscaled spatial factors in §4.4.
No loss is needed when there are only Z directions. -/
def localGrowth (k : ℕ) (s : ℝ) (v : Vel) : ℝ :=
  if k = 0 then 1 else D (bracket v) ^ k + (s ^ (k - 1))⁻¹ * Lambda s ^ 2

/-- Positivity of the unscaled growth factor. -/
theorem localGrowth_pos (k : ℕ) {s : ℝ} (hs : 0 < s) (v : Vel) :
    0 < localGrowth k s v := by
  have hD := D_pos (bracket_pos v)
  unfold localGrowth
  split <;> positivity

/-- One numerical choice for the order-k profile estimate (2.2). -/
def datumNormConst (k : ℕ) : ℝ := Classical.choose (normBound_P k)

/-- The selected constant is nonnegative. -/
theorem datumNormConst_nonneg (k : ℕ) : 0 ≤ datumNormConst k :=
  (Classical.choose_spec (normBound_P k)).1

/-- The selected constant works uniformly on the whole time interval. -/
theorem normBound_initial (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    NormBound k s (datumNormConst k) initial :=
  (Classical.choose_spec (normBound_P k)).2 s hs hs'

/-- Incoming mixed derivatives pay a factor D for each spatial direction. -/
theorem initial_mixed_bound {n : ℕ} (I : Word n) (q : Phase) :
    |mixed I 1 initial q| ≤
      2 ^ n * datumNormConst n * P q.1 q.2 * D (bracket q.2) ^ wCount I := by
  have hp := P_pos q.1 q.2
  have hD := D_pos (bracket_pos q.2)
  have hc := datumNormConst_nonneg n
  have hz : zeta q.1 q.2 ≤ D (bracket q.2) := div_le_self hD.le (one_le_bracket _)
  have hl : lam 1 q.1 q.2 ≤ 2 * D (bracket q.2) := by
    unfold lam
    linarith only [hz, one_le_D (one_le_bracket q.2)]
  have hb := pow_le_pow_left₀ (zero_le_one.trans (one_le_lam zero_le_one q.1 q.2)) hl
    (wCount I)
  rw [mul_pow] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Bernstein.wCount_le I)) (pow_nonneg hD.le _))
  refine (normBound_initial n zero_le_one le_rfl le_rfl I q).trans ?_
  rw [weight]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' hp.le) hc).trans_eq (by ring)

/-- A common coefficient for the unscaled mixed derivatives at order n.
The factor four also covers up to two scaled spatial directions at sD ≤ 1. -/
def localGConst (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * C n + 2 ^ n * datumNormConst n + Singularity.crudeConst C n

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- The constant dominates the low-cost bound from (3.1). -/
theorem four_mul_le_localGConst (hg : Controlled ε C g) (n : ℕ) :
    4 * C n ≤ localGConst C n := by
  have hc := hg.const_pos n
  have hp := datumNormConst_nonneg n
  unfold localGConst Singularity.crudeConst
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- Nonnegativity of the constant for unscaled derivatives. -/
theorem localGConst_nonneg (hg : Controlled ε C g) (n : ℕ) : 0 ≤ localGConst C n :=
  (mul_nonneg (by norm_num) (hg.const_pos n).le).trans (four_mul_le_localGConst hg n)

/-- Uniform global estimate for g and its unscaled words before focusing. -/
theorem Controlled.local_g (hg : Controlled ε C g) {n : ℕ} (I : Word n)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixed I 1 (g t) q| ≤ localGConst C n * P q.1 q.2 *
      localGrowth (wCount I) (1 - t) q.2 := by
  have hs := sub_pos.mpr ht.2
  have hp := P_pos q.1 q.2
  have hD := D_pos (bracket_pos q.2)
  have hC := hg.const_pos n
  by_cases hI : wCount I = 0
  · have h := hg.norm n t ht le_rfl I q
    rw [Bernstein.mixed_eq_pow I (1 - t), hI, pow_zero, one_mul, weight, pow_zero, mul_one] at h
    rw [localGrowth, ite_eq_left hI, mul_one]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((show C n ≤ 4 * C n by linarith only [hC]).trans (four_mul_le_localGConst hg n)) hp.le)
  let a := D (bracket q.2) ^ wCount I
  let r := ((1 - t) ^ (wCount I - 1))⁻¹ * Lambda (1 - t) ^ 2
  let K := 2 ^ n * datumNormConst n
  let A := Singularity.crudeConst C n
  have ha : 0 ≤ a := pow_nonneg hD.le _
  have hr : 0 ≤ r := by unfold r; positivity
  have hK : 0 ≤ K := mul_nonneg (by positivity) (datumNormConst_nonneg n)
  have hA : 0 ≤ A := by unfold A Singularity.crudeConst; positivity
  have hbr := Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket q.2)
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h₁ : |mixed I 1 (g t) q - mixed I 1 initial q| ≤ A * P q.1 q.2 * (a + r) := by
    refine (Singularity.crude hg I (Nat.one_le_iff_ne_zero.mpr hI) ht q).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA hg.small) hp.le)
      (add_le_add_left (mul_le_of_le_one_left ha hbr) r)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) ha) hr)
      (mul_nonneg hA hp.le)
  have h₂ : |mixed I 1 initial q| ≤ K * P q.1 q.2 * (a + r) :=
    (initial_mixed_bound I q).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (mul_nonneg hK hp.le))
  rw [localGrowth, ite_eq_right hI]
  calc
    _ ≤ |mixed I 1 (g t) q - mixed I 1 initial q| + |mixed I 1 initial q| :=
      sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
    _ ≤ A * P q.1 q.2 * (a + r) + K * P q.1 q.2 * (a + r) := add_le_add h₁ h₂
    _ = (A + K) * P q.1 q.2 * (a + r) := by ring
    _ ≤ _ := by
      have hle : A + K ≤ localGConst C n := by
        change A + K ≤ 4 * C n + K + A
        linarith only [hC]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hp.le)
        (add_nonneg ha hr)

end Landau
