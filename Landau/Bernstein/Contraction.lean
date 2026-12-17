module

public import Landau.Bernstein.Bounds
public import Landau.Bernstein.Leibniz

/-!
# The cost of the velocity Hessian

For the terms in (3.5) (`eq:prod`) with two or more derivatives on
the matrix, we can afford the full Y Hessian of the other factor.
`abs_hessian_mixed_le` pays two powers of λ by expanding each Y as Z + W.
`diffuse_mixed_le` cancels them against the bound on the matrix and
keeps the sharp rate from (3.2) (`eq:rhs`).
-/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace Landau.Bernstein

variable {n k : ℕ} {s C N a : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat}

/-- The exact identity Y = Z + W for one direction. -/
theorem yDir_eq (s : ℝ) (i : Fin 3) :
    yDir s i = dir s (false, i) + dir s (true, i) := by
  simp [yDir, dir]

/-- Adding j W factors to a weight costs exactly λʲ. -/
theorem pWeight_add (i j : ℕ) (s : ℝ) (q : Phase) :
    pWeight (i + j) s q = pWeight i s q * lam s q.1 q.2 ^ j := by
  rw [pWeight, weight, pow_add, ← mul_assoc]
  rfl

/-- A single added derivative costs at most one λ. -/
theorem pWeight_prepend_le (d : Direction) (I : Word n) (hs : 0 ≤ s) (q : Phase) :
    pWeight (wCount (prepend d I)) s q ≤ pWeight (wCount I) s q * lam s q.1 q.2 := by
  rw [wCount_prepend, add_comm, pWeight_add]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (one_le_lam hs _ _) (cost_le_one d)).trans_eq (pow_one _))
    (pWeight_pos _ hs q).le

/-- The two replacement words for Y applied to a mixed derivative. -/
theorem yGrad_mixed (I : Word n) (s : ℝ) (hg : ContDiff ℝ ∞ g) (q : Phase) (j : Fin 3) :
    yGrad s (mixed I s g) q j =
      mixed (prepend (false, j) I) s g q + mixed (prepend (true, j) I) s g q := by
  rw [yGrad_apply, yDir_eq, map_add, mixed_cons _ _ _ hg, mixed_cons _ _ _ hg]
  rfl

/-- Two replacement words with one Y derivative remaining. This is the split
used for the one-derivative commutator in §3.2. -/
theorem hessian_mixed (I : Word n) (s : ℝ) (hg : ContDiff ℝ ∞ g)
    (q : Phase) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (mixed I s g)) q (yDir s i) (yDir s j) =
      yGrad s (mixed (prepend (false, j) I) s g) q i +
      yGrad s (mixed (prepend (true, j) I) s g) q i := by
  have he : directional (yDir s j) (mixed I s g) =
      fun p => mixed (prepend (false, j) I) s g p + mixed (prepend (true, j) I) s g p :=
    funext (fun p => yGrad_mixed I s hg p j)
  rw [← directional_twice _ _ (mixed_smooth I s hg), he,
    directional_add _ (mixed_smooth _ _ hg) (mixed_smooth _ _ hg)]
  rfl

/-- The normalised cost of one Y acting on a word. -/
theorem abs_yGrad_mixed_le (I : Word n) (hs : 0 ≤ s) (hN : 0 ≤ N)
    (hg : ContDiff ℝ ∞ g) (hn : NormBound (n + 1) s N g) (q : Phase) (j : Fin 3) :
    |yGrad s (mixed I s g) q j| ≤ 2 * N * pWeight (wCount I) s q * lam s q.1 q.2 := by
  have hb (d : Direction) :
      |mixed (prepend d I) s g q| ≤ N * (pWeight (wCount I) s q * lam s q.1 q.2) :=
    (hn le_rfl (prepend d I) q).trans (mul_le_mul_of_nonneg_left (pWeight_prepend_le d I hs q) hN)
  rw [yGrad_mixed I s hg]
  exact (abs_add_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))

/-- Two Y derivatives cost four normalised words and two powers of λ. -/
theorem abs_hessian_mixed_le (I : Word n) (hs : 0 ≤ s) (hN : 0 ≤ N)
    (hg : ContDiff ℝ ∞ g) (hn : NormBound (n + 2) s N g) (q : Phase) (i j : Fin 3) :
    |fderiv ℝ (fderiv ℝ (mixed I s g)) q (yDir s i) (yDir s j)| ≤
      4 * N * pWeight (wCount I) s q * lam s q.1 q.2 ^ 2 := by
  have hl := zero_lt_one.trans_le (one_le_lam hs q.1 q.2)
  have hb (d : Direction) :
      |yGrad s (mixed (prepend d I) s g) q i| ≤
        2 * N * (pWeight (wCount I) s q * lam s q.1 q.2) * lam s q.1 q.2 :=
    (abs_yGrad_mixed_le (prepend d I) hs hN hg hn q i).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pWeight_prepend_le d I hs q) (by positivity)) hl.le)
  rw [hessian_mixed I s hg]
  exact (abs_add_le _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))

/-- A componentwise bound for a three-vector gives a bound for the sum. -/
theorem abs_sum_three {f : Fin 3 → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 3 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

/-- A componentwise bound for a matrix contraction gives the dimension factor nine. -/
theorem abs_sum_matrix {f : Fin 3 → Fin 3 → ℝ} {B : ℝ} (h : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, f i j| ≤ 9 * B :=
  (abs_sum_three (fun i => abs_sum_three (h i))).trans_eq (by ring)

/-- Estimate the frozen contraction, cancelling the λ² cost of the Hessian. -/
theorem diffuse_le {M F : ℝ} {B : Mat} {f : Phase → ℝ} {q : Phase}
    (hF : 0 ≤ F) (hB : ∀ i j, |B i j| * lam s q.1 q.2 ^ 2 ≤ M)
    (hf : ∀ i j, |fderiv ℝ (fderiv ℝ f) q (yDir s i) (yDir s j)| ≤ F * lam s q.1 q.2 ^ 2) :
    |diffuse s B f q| ≤ 9 * (M * F) := by
  refine abs_sum_matrix fun i j => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hf i j) (abs_nonneg _)).trans ?_
  rw [mul_comm F, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB i j) hF

/-- Product estimate with the full rate. In particular this is (3.5) after
replacing the rate by Λ and absorbing the numerical factor. -/
theorem diffuse_mixed_le (I : Word n) {B : Mat} {q : Phase} {F : ℝ} (j : ℕ)
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hg : ContDiff ℝ ∞ g) (hn : NormBound (n + 2) s N g)
    (hB : ∀ i l, |B i l| * lam s q.1 q.2 ^ 2 ≤ F * lam s q.1 q.2 ^ j * Rate s q.2) :
    |diffuse s B (mixed I s g) q| ≤
      36 * F * N * pWeight (j + wCount I) s q * Rate s q.2 := by
  have hp := pWeight_pos (wCount I) hs q
  refine (diffuse_le (F := 4 * N * pWeight (wCount I) s q) (by positivity) hB
    (abs_hessian_mixed_le I hs hN hg hn q)).trans_eq ?_
  rw [add_comm j, pWeight_add]
  ring

namespace Slice

variable (H : Slice k s C a g h χ A)
include H

/-- A contraction against the undifferentiated coefficient. -/
theorem leading {n : ℕ} (I : Word n) {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (hN : 0 ≤ N) (hn : NormBound (n + 2) s N f) (q : Phase) :
    |diffuse s (A q) (mixed I s f) q| ≤
      36 * C * N * pWeight (wCount I) s q * Rate s q.2 := by
  have hB (i j : Fin 3) :
      |A q i j| * lam s q.1 q.2 ^ 2 ≤ C * lam s q.1 q.2 ^ 0 * Rate s q.2 := by
    simpa only [pow_zero, mul_one] using H.entry_rate q i j
  simpa only [zero_add] using diffuse_mixed_le I 0 H.time.1.le hN hf hn hB

/-- Estimates for a term with several derivatives on the coefficient. The
factor 1 + a is linear even at the induction order. -/
theorem product {l r : ℕ} (J : Word l) (I : Word r) (hl : l ≤ k)
    (hr : r + 2 ≤ k) (hlr : l + r ≤ k) (q : Phase) :
    |diffuse s (matrixWord J s A q) (mixed I s g) q| ≤
      36 * C ^ 2 * (1 + a) * pWeight (wCount J + wCount I) s q * Rate s q.2 := by
  have hN := mul_nonneg H.pos.le (zero_le_one.trans (one_le_growth H.height k (r + 2)))
  have hh := diffuse_mixed_le I (wCount J) H.time.1.le hN H.current
    (H.norm (r + 2) hr) (H.coeff hl J q)
  refine hh.trans ?_
  have hp := pWeight_pos (wCount J + wCount I) H.time.1.le q
  have hrp := H.rate_pos q
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.le) hrp.le
  rw [show 36 * (C * growth k a l) * (C * growth k a (r + 2)) =
    36 * C ^ 2 * (growth k a l * growth k a (r + 2)) by ring]
  exact mul_le_mul_of_nonneg_left (growth_mul_le H.height (by omega)) (by positivity)

/-- The matrix derivatives applied to the incoming part of the profile, including
the case where just one derivative lands on the coefficient. -/
theorem incoming {l r : ℕ} (J : Word l) (I : Word r) (hl : l ≤ 2)
    (hlr : l + r ≤ k) (q : Phase) :
    |diffuse s (matrixWord J s A q) (mixed I s initial) q| ≤
      36 * C ^ 2 * pWeight (wCount J + wCount I) s q * Rate s q.2 := by
  have hN : NormBound (r + 2) s C initial :=
    normBound_mono H.time.1.le (by omega) le_rfl H.profile
  have hh := diffuse_mixed_le I (wCount J) H.time.1.le H.pos.le initial_smooth
    hN (H.coeff (by omega) J q)
  rw [growth_low hl, mul_one] at hh
  exact hh.trans_eq (by ring)

end Slice
end Landau.Bernstein
