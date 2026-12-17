module

public import Landau.Bernstein.Contraction

/-!
# The differentiated reaction term

In (3.3) (`eq:delay`) the two input factors both have the profile value
P as a weight. The extra P pays the rate in `eq:rhs`. Using the length
constraint on the two words in the product shows that at most one factor
needs the highest norm. This yields `Slice.reaction_le` with linear growth
in the barrier height at every order.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Landau.Bernstein

/-- The cut-off reaction in the delayed equation, before multiplying by ε. -/
def reaction (χ h : Phase → ℝ) (q : Phase) : ℝ := 8 * Real.pi * χ q ^ 2 * h q ^ 2

/-- The numerical constant from applying the Leibniz rule twice. -/
def reactionCost (k : ℕ) (C : ℝ) : ℝ := 8 * Real.pi * (2 : ℝ) ^ k * 2 ^ k * C ^ 3

/-- Nonnegativity of the reaction constant. -/
theorem reactionCost_nonneg (k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ reactionCost k C := by
  unfold reactionCost
  positivity

/-- Multiplying two weights gives one weight at the combined order and one
extra factor of the incoming profile. -/
theorem pWeight_mul (i j : ℕ) (s : ℝ) (q : Phase) :
    pWeight i s q * pWeight j s q = pWeight (i + j) s q * initial q := by
  simp only [pWeight, weight, initial, pow_add]
  ring

/-- Increasing the number of W derivatives can only increase the weight. -/
theorem pWeight_mono {i j : ℕ} (h : i ≤ j) {s : ℝ} (hs : 0 ≤ s) (q : Phase) :
    pWeight i s q ≤ pWeight j s q :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_lam hs _ _) h) (P_pos _ _).le

namespace Slice

variable {k n : ℕ} {s C a : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat}
    (H : Slice k s C a g h χ A)
include H

/-- Spatial smoothness of the cut-off reaction. -/
theorem reaction_smooth : ContDiff ℝ ∞ (reaction χ h) :=
  (contDiff_const.mul (H.cutoff.pow 2)).mul (H.delayed.pow 2)

/-- Bound the square of the delayed input with the sharp rate. -/
theorem past_sq_le (hn : n ≤ k) (I : Word n) (q : Phase) :
    |mixed I s (fun p => h p ^ 2) q| ≤
      (2 : ℝ) ^ k * C ^ 2 * (1 + a) * pWeight (wCount I) s q * Rate s q.2 := by
  have hs := H.time.1.le
  have ha := H.height
  have hC := H.pos
  have hp := pWeight_pos (wCount I) hs q
  have hr := H.rate_pos q
  have hlocal : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ h p := Eventually.of_forall fun _ => H.delayed.contDiffAt
  rw [show (fun p => h p ^ 2) = (fun p => h p * h p) from funext fun p => sq _]
  refine (abs_mixed_mul_le I s hlocal hlocal
    (B := C ^ 2 * (1 + a) * pWeight (wCount I) s q * Rate s q.2) ?_).trans ?_
  · intro l r J K hlen hcount
    rw [abs_mul]
    have hj := H.past l (by omega) le_rfl J q
    have hk := H.past r (by omega) le_rfl K q
    refine (mul_le_mul hj hk (abs_nonneg _) ((abs_nonneg _).trans hj)).trans ?_
    change C * growth k a l * pWeight (wCount J) s q *
      (C * growth k a r * pWeight (wCount K) s q) ≤ _
    calc
      _ = C ^ 2 * (growth k a l * growth k a r) *
            (pWeight (wCount J) s q * pWeight (wCount K) s q) := by ring
      _ = C ^ 2 * (growth k a l * growth k a r) * pWeight (wCount I) s q * initial q := by
        simp only [pWeight_mul, hcount, mul_assoc]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (growth_mul_le ha (by omega)) (sq_nonneg _)) hp.le)
        (initial_le_rate H.time q) (P_pos _ _).le (by positivity)
  · rw [show (2 : ℝ) ^ k * C ^ 2 * (1 + a) * pWeight (wCount I) s q * Rate s q.2 =
      (2 : ℝ) ^ k * (C ^ 2 * (1 + a) * pWeight (wCount I) s q * Rate s q.2) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

/-- Every commuted reaction term is bounded by one copy of the highest norm,
with the factor P accounting for the improved velocity rate. -/
theorem reaction_le (hn : n ≤ k) (I : Word n) (q : Phase) :
    |mixed I s (reaction χ h) q| ≤
      reactionCost k C * (1 + a) * pWeight (wCount I) s q * Rate s q.2 := by
  have hs := H.time.1.le
  have ha := H.height
  have hC := H.pos
  have hp := pWeight_pos (wCount I) hs q
  have hr := H.rate_pos q
  let U := (2 : ℝ) ^ k * C ^ 2 * (1 + a) * pWeight (wCount I) s q * Rate s q.2
  have hu : 0 ≤ U := by unfold U; positivity
  have hcut : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ (fun p => χ p ^ 2) p :=
    Eventually.of_forall fun _ => (H.cutoff.pow 2).contDiffAt
  have hsq : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ (fun p => h p ^ 2) p :=
    Eventually.of_forall fun _ => (H.delayed.pow 2).contDiffAt
  have hb : |mixed I s (fun p => χ p ^ 2 * h p ^ 2) q| ≤ (2 : ℝ) ^ n * (C * U) := by
    refine abs_mixed_mul_le I s hcut hsq ?_
    intro l r J K hlen hcount
    rw [abs_mul]
    refine mul_le_mul (H.cut (by omega) J q) ((H.past_sq_le (by omega) K q).trans ?_)
      (abs_nonneg _) hC.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pWeight_mono (by omega : wCount K ≤ wCount I) hs q)
        (by positivity)) hr.le
  have he : reaction χ h = fun p => 8 * Real.pi * (χ p ^ 2 * h p ^ 2) :=
    funext fun _ => mul_assoc _ _ _
  rw [he, mixed_const_mul I s _ ((H.cutoff.pow 2).mul (H.delayed.pow 2)) q,
    abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  refine (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
      (mul_nonneg hC.le hu))) (by positivity)).trans_eq ?_
  unfold U reactionCost
  ring

end Slice
end Landau.Bernstein
