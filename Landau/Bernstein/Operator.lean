module

public import Landau.Bernstein.Reaction

/-!
# The matrix commutator and the sharp right-hand side estimate

This module proves the exact finite sum in `eq:comm` by expanding all
nine components using the same family of derivative assignments.
When two extra derivatives are available, `Slice.forcing_le` applies the
product estimate to every term and gives `eq:rhs`. The estimates at the
highest order are handled separately, keeping the gradient squares.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace Landau.Bernstein

variable {k n : ℕ} {s a C ε : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat}

/-- Diffusion with a varying coefficient matrix. -/
def principal (s : ℝ) (A : Phase → Mat) (g : Phase → ℝ) (q : Phase) : ℝ :=
  diffuse s (A q) g q

/-- The right hand side of (3.3), retaining the coefficient as a separate argument. -/
def forcing (ε s : ℝ) (g h χ : Phase → ℝ) (A : Phase → Mat) (q : Phase) : ℝ :=
  ε * (principal s A g q + reaction χ h q)

/-- The commutator in (3.4), containing all terms with a differentiated coefficient. -/
def commutator (I : Word n) (s : ℝ) (A : Phase → Mat) (g : Phase → ℝ) (q : Phase) : ℝ :=
  mixed I s (principal s A g) q - diffuse s (A q) (mixed I s g) q

/-- The coefficient and the supplied cut-off and density give the actual delayed
right hand side, without freezing the time in the translation. -/
theorem delayedRhs_eq_forcing (ε : ℝ) (m : ℕ) (g : ℝ → Phase → ℝ) (t : ℝ) :
    delayedRhs ε m g t = forcing ε (1 - t) (g t) (g (delay m t)) (cutoff m)
      (cutMatrix (cutoff m) (1 - t) (g (delay m t))) := rfl

/-- Each scalar component of the spatial Hessian is smooth. -/
theorem hessian_smooth (v w : Phase) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ (fderiv ℝ g) p v w) := by
  rw [← funext (directional_twice v w hg)]
  exact directional_smooth v (directional_smooth w hg)

/-- Smoothness of the principal part. -/
theorem principal_smooth (s : ℝ) (hg : ContDiff ℝ ∞ g)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun p => A p i j)) : ContDiff ℝ ∞ (principal s A g) := by
  unfold principal diffuse
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (hA i j).mul (hessian_smooth (yDir s i) (yDir s j) hg)

/-- The exact sum over nonempty coefficient hits in (3.4). -/
theorem Expansion.commutator_eq {I : Word n} (e : Expansion I) (s : ℝ)
    (hg : ContDiff ℝ ∞ g) (hA : ∀ i j, ContDiff ℝ ∞ (fun p => A p i j)) (q : Phase) :
    commutator I s A g q =
      ∑ z, diffuse s (matrixWord (e.part z).left s A q) (mixed (e.part z).right s g) q := by
  let D (i j : Fin 3) (p : Phase) := fderiv ℝ (fderiv ℝ g) p (yDir s i) (yDir s j)
  let F (i j : Fin 3) (p : Phase) := A p i j * D i j p
  have hD (i j : Fin 3) : ContDiff ℝ ∞ (D i j) := hessian_smooth _ _ hg
  have hF (i j : Fin 3) : ContDiff ℝ ∞ (F i j) := (hA i j).mul (hD i j)
  have hsum (i : Fin 3) : ContDiff ℝ ∞ (fun p => ∑ j, F i j p) :=
    ContDiff.sum (fun j _ => hF i j)
  have hm (i j : Fin 3) : mixed I s (F i j) q = A q i j *
      fderiv ℝ (fderiv ℝ (mixed I s g)) q (yDir s i) (yDir s j) +
      ∑ z, matrixWord (e.part z).left s A q i j *
        fderiv ℝ (fderiv ℝ (mixed (e.part z).right s g)) q (yDir s i) (yDir s j) := by
    have he := e.mul s (hA i j) (hD i j) q
    unfold D at he
    simp_rw [mixed_hessian _ s _ _ hg] at he
    exact he
  have he : mixed I s (principal s A g) q = ∑ i, ∑ j, mixed I s (F i j) q := by
    refine (mixed_sum I s Finset.univ (fun i p => ∑ j, F i j p) (fun i _ => hsum i) q).trans ?_
    exact Finset.sum_congr rfl fun i _ => mixed_sum I s Finset.univ (F i) (fun j _ => hF i j) q
  rw [commutator, he]
  simp only [hm, Finset.sum_add_distrib, diffuse, add_sub_cancel_left]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Uniform estimate for an expansion with its leading contribution included. -/
theorem Expansion.abs_add_sum_le {I : Word n} (e : Expansion I) (hn : n ≤ k)
    {f : e.ι → ℝ} {u B : ℝ} (hu : |u| ≤ B) (hf : ∀ i, |f i| ≤ B) :
    |u + ∑ i, f i| ≤ (2 : ℝ) ^ k * B := by
  have hcard : (Fintype.card e.ι : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast e.card
  have hb := (abs_nonneg _).trans hu
  refine (abs_add_le _ _).trans ((add_le_add hu
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hf i))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, ← add_one_mul, hcard]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hb

/-- A constant for the complete differentiated right hand side in (3.2). -/
def forcingCost (k : ℕ) (C : ℝ) : ℝ := (2 : ℝ) ^ k * (36 * C ^ 2) + reactionCost k C

/-- Nonnegativity of the constant in (3.2). -/
theorem forcingCost_nonneg (k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ forcingCost k C :=
  add_nonneg (by positivity) (reactionCost_nonneg k hC)

namespace Slice

variable (H : Slice k s C a g h χ A)
include H

/-- Separate the principal and the reaction terms before any estimates. -/
theorem mixed_forcing (I : Word n) (ε : ℝ) (q : Phase) :
    mixed I s (forcing ε s g h χ A) q =
      ε * (mixed I s (principal s A g) q + mixed I s (reaction χ h) q) := by
  have hp := principal_smooth s H.current H.matrix
  unfold forcing
  rw [mixed_const_mul I s ε (hp.add H.reaction_smooth) q, mixed_add I s hp H.reaction_smooth]

/-- With two spare orders the mixed diffusion is estimated term by term, including
the one-hit terms. This preserves both parts of the rate from §2. -/
theorem principal_le (hn : n + 2 ≤ k) (I : Word n) (q : Phase) :
    |mixed I s (principal s A g) q| ≤
      (2 : ℝ) ^ k * (36 * C ^ 2 * (1 + a) * pWeight (wCount I) s q * Rate s q.2) := by
  let e := expansion I
  have he := e.commutator_eq s H.current H.matrix q
  rw [commutator, sub_eq_iff_eq_add'] at he
  rw [he]
  refine e.abs_add_sum_le (by omega) ?_ ?_
  · have hN := mul_nonneg H.pos.le (zero_le_one.trans (one_le_growth H.height k (n + 2)))
    refine (H.leading I H.current hN (H.norm _ hn) q).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (pWeight_pos _ H.time.1.le q).le) (H.rate_pos q).le
    rw [show 36 * C * (C * growth k a (n + 2)) =
      36 * C ^ 2 * growth k a (n + 2) by ring]
    exact mul_le_mul_of_nonneg_left (growth_le H.height _ _) (by positivity)
  · intro z
    have hlen := (e.part z).lengths
    have h := H.product (e.part z).left (e.part z).right (by omega) (by omega) (by omega) q
    rw [(e.part z).counts] at h
    exact h

/-- The sharp rate in (3.2) follows by differentiating the right hand side
after the all-order bounds have been established. -/
theorem forcing_le (ha : a = 0) (hε : 0 ≤ ε) (hn : n + 2 ≤ k) (I : Word n) (q : Phase) :
    |mixed I s (forcing ε s g h χ A) q| ≤
      forcingCost k C * ε * weight (wCount I) s q.1 q.2 * Rate s q.2 := by
  rw [H.mixed_forcing, abs_mul, abs_of_nonneg hε]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (H.principal_le hn I q) (H.reaction_le (by omega) I q))) hε).trans_eq ?_
  rw [ha]
  unfold forcingCost pWeight
  ring

end Slice
end Landau.Bernstein
