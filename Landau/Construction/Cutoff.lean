module

public import Landau.Construction.Delay
public import Landau.Diffusion.Geometry

/-!
# Uniform control of differentiations of the cut-off

In (3.3) (`eq:delay`) we rescale a fixed smooth function by 1/n. An
order-l differential gains the factor n⁻ˡ. This controls both χ and χ²,
including mixed words at all times on the approximating slab. The
statements below also cover the zeroth derivative.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff

namespace Landau

/-- Directions Z and W have length at most one when 0 ≤ s ≤ 1. -/
theorem norm_dir_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (d : Direction) : ‖dir s d‖ ≤ 1 := by
  unfold dir
  split <;> simp [Prod.norm_def, norm_smul, Real.norm_of_nonneg hs.1, hs.2]

/-- Each commuted derivative is dominated by the corresponding Fréchet norm. -/
theorem mixed_le_norm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {l : ℕ} (I : Word l)
    (f : Phase → ℝ) (q : Phase) :
    |mixed I s f q| ≤ ‖iteratedFDeriv ℝ l f q‖ := by
  rw [mixed, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ l f q).le_opNorm _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_dir_le hs _)

/-- Uniform derivative bounds under every dilation of a compactly supported
smooth phase function by a scalar of norm at most one. -/
theorem mixed_dilation_bound {b : Phase → ℝ} (hb : HasCompactSupport b)
    (hd : ContDiff ℝ ∞ b) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ), 0 < n → ∀ {l : ℕ}, l ≤ k → ∀ (I : Word l) (s : ℝ),
      s ∈ Icc 0 1 → ∀ q, |mixed I s (fun p => b ((n : ℝ)⁻¹ • p)) q| ≤ A := by
  obtain ⟨C, _, hC⟩ := hb.exists_bound_iteratedFDeriv hd k
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro n hn l hl I s hs q
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine (mixed_le_norm hs I _ q).trans ?_
  rw [iteratedFDeriv_comp_const_smul _ (hd.of_le (m := l) (by simp)),
    norm_smul, norm_pow, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn'))).trans
      ((hC _ hl _).trans (le_max_right _ _))

/-- A common constant for χ and χ², independent of the approximation index. -/
theorem cutoff_mixed_bound (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ), 0 < n → ∀ {l : ℕ}, l ≤ k → ∀ (I : Word l) (s : ℝ),
      s ∈ Icc 0 1 → ∀ q, |mixed I s (cutoff n) q| ≤ A ∧
        |mixed I s (fun p => cutoff n p ^ 2) q| ≤ A := by
  let b : Phase → ℝ := unitBump (E := Phase)
  have hb : HasCompactSupport b := (unitBump (E := Phase)).hasCompactSupport
  have hd : ContDiff ℝ ∞ b := (unitBump (E := Phase)).contDiff
  have hsq : HasCompactSupport (fun p => b p ^ 2) := by
    simp only [sq]
    exact hb.mul_right
  obtain ⟨A, hA, hA'⟩ := mixed_dilation_bound hb hd k
  obtain ⟨B, _, hB'⟩ := mixed_dilation_bound hsq (hd.pow 2) k
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro n hn l hl I s hs q
  exact ⟨(hA' n hn hl I s hs q).trans (le_max_left _ _),
    (hB' n hn hl I s hs q).trans (le_max_right _ _)⟩

end Landau
