module

public import Landau.Bernstein.OneHit

/-!
# The normalised equation and Bernstein inequality

Combine the exact expansion with the bounds for the incoming profile,
the weight, the two kinds of coefficient derivative and the reaction term.
The resulting estimate for (3.4) involves the same linear growth factor at
every order. At a spatial maximum the diffusion squares absorb the gradient
term. The result `Slice.peak` is the instantaneous estimate of §3.2.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Landau.Bernstein

variable {k n : ℕ} {s ε a C : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat}

/-- Constant for all expansion terms, the weight error and the reaction. -/
def residualCost (k : ℕ) (C : ℝ) : ℝ :=
  (2 : ℝ) ^ k * (60 * C ^ 2) + 15 * C ^ 2 + reactionCost k C

/-- The constant in the commuted equation is nonnegative. -/
theorem residualCost_nonneg (k : ℕ) (hC : 0 ≤ C) : 0 ≤ residualCost k C :=
  add_nonneg (by positivity) (reactionCost_nonneg k hC)

/-- Numerical coefficient of εΛ in the maximum principle. -/
def peakCost (k : ℕ) (C : ℝ) : ℝ := peakFactor k (residualCost k C)

/-- All comparison constants used for the scalar barrier are positive. -/
theorem peakCost_pos (k : ℕ) (hC : 0 ≤ C) : 0 < peakCost k C :=
  peakFactor_pos k (residualCost_nonneg k hC)

namespace Slice

variable (H : Slice k s C a g h χ A)
include H

/-- Exchange the rate times the allowed growth for the scalar envelope. -/
theorem replace_rate {x B : ℝ} (hB : 0 ≤ B) (j : ℕ) (q : Phase)
    (hx : |x| ≤ B * (1 + a) * pWeight j s q * Rate s q.2) :
    |x| ≤ B * pWeight j s q * localEnvelope k s a A g q := by
  have hp := pWeight_pos j H.time.1.le q
  refine hx.trans ?_
  rw [show B * (1 + a) * pWeight j s q * Rate s q.2 =
    B * pWeight j s q * ((1 + a) * Rate s q.2) by ring]
  exact mul_le_mul_of_nonneg_left (H.rate_growth_le q) (by positivity)

/-- The same bound is valid for every nonempty allocation of derivatives
to the matrix, including when just one derivative hits it. -/
theorem hit_le {l r : ℕ} (hl : 0 < l) (hlr : l + r ≤ k) (J : Word l) (I : Word r)
    (q : Phase) (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |diffuse s (matrixWord J s A q) (mixed I s g) q| ≤
      60 * C ^ 2 * pWeight (wCount J + wCount I) s q * localEnvelope k s a A g q := by
  by_cases he : l = 1
  · subst l
    exact H.one_le_of_energy hlr J I q hq
  · have hp := pWeight_pos (wCount J + wCount I) H.time.1.le q
    refine (H.replace_rate (by positivity) _ _ (H.product J I (by omega) (by omega) hlr q)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hp.le) (H.local_nonneg q)

/-- The incoming leading term and the entire matrix commutator. -/
theorem commutator_le (hn : n ≤ k) (I : Word n) (q : Phase)
    (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |diffuse s (A q) (mixed I s initial) q + commutator I s A g q| ≤
      (2 : ℝ) ^ k *
        (60 * C ^ 2 * pWeight (wCount I) s q * localEnvelope k s a A g q) := by
  let e := expansion I
  rw [e.commutator_eq s H.current H.matrix]
  refine e.abs_add_sum_le hn ?_ ?_
  · have hP : NormBound (n + 2) s C initial :=
      normBound_mono H.time.1.le (by omega) le_rfl H.profile
    have hp := pWeight_pos (wCount I) H.time.1.le q
    refine (H.leading I initial_smooth H.pos.le hP q).trans ?_
    rw [show 36 * C * C = 36 * C ^ 2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hp.le) (H.rate_le q)
      (H.rate_pos q).le (by positivity)
  · intro z
    have hu := H.hit_le (e.part z).pos ((e.part z).lengths.le.trans hn)
      (e.part z).left (e.part z).right q hq
    rw [(e.part z).counts] at hu
    exact hu

/-- Equation (3.4) after moving the principal part and damping to the left.
The division by the weight is applied only after the top diffusion cancels. -/
theorem residual_eq (I : Word n) (ε : ℝ) (q : Phase) :
    residual I ε s (A q) (g - initial) (forcing ε s g h χ A) q =
      ε * (diffuse s (A q) (mixed I s initial) q + commutator I s A g q +
        weightError I s (A q) (g - initial) q + mixed I s (reaction χ h) q) /
          pWeight (wCount I) s q := by
  have hp := pWeight_pos (wCount I) H.time.1.le q
  rw [residual, H.mixed_forcing, commutator, H.diffuse_mixed_eq]
  field_simp
  ring

/-- No derivative of order k+1 remains outside the dissipation. -/
theorem residual_le (hε : 0 ≤ ε) (hn : n ≤ k) (I : Word n) (q : Phase)
    (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |residual I ε s (A q) (g - initial) (forcing ε s g h χ A) q| ≤
      ε * residualCost k C * localEnvelope k s a A g q := by
  have hp := pWeight_pos (wCount I) H.time.1.le q
  have hb := H.commutator_le hn I q hq
  have hw := H.weightError_le hn I q hq
  have hr := H.replace_rate (reactionCost_nonneg k H.pos.le) _ _ (H.reaction_le hn I q)
  rw [H.residual_eq, abs_div, abs_mul, abs_of_pos hp, abs_of_nonneg hε, div_le_iff₀ hp]
  have hv := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb hw)) hr)
  refine (mul_le_mul_of_nonneg_left hv hε).trans_eq ?_
  unfold residualCost
  ring

/-- The spatial maximum estimate with a single growth factor for the
height, independent of the cut-off radius and of higher solution norms. -/
theorem peak (hε : 0 ≤ ε) (q : Phase)
    (hmax : ∀ p, energy k s (g - initial) p ≤ energy k s (g - initial) q)
    (hq : energy k s (g - initial) q ≤ a ^ 2) :
    energyDt k s (g - initial) (forcing ε s g h χ A) q ≤
      peakCost k C * ε * Lambda s * (a ^ 2 + a) :=
  energy_peak_estimate H.time.1.le H.log_pos.le hε (residualCost_nonneg k H.pos.le)
    H.height (H.psd q) H.perturb_smooth hmax hq
    (fun _ hn I => H.residual_le hε hn I q hq)

end Slice
end Landau.Bernstein
