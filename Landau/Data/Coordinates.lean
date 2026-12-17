module

public import Landau.Bernstein.Words
public import Landau.Diffusion.Geometry
public import Mathlib.Tactic.FinCases

/-!
# From the six coordinate directions to operator norms

Sections 2 and 4.1, (2.2) (`eq:weight`) and (3.1) (`eq:norm`).
The sum of the absolute coordinate coefficients controls the operator
norm of a multilinear form. The estimate `norm_le_sum_word` applies at
all orders, including zero. `norm_iteratedFDeriv_le_of_mixed` takes a
uniform bound on the unscaled words.
-/

@[expose] public section
noncomputable section

namespace Landau

/-- Coefficient of a phase vector along a Z or unscaled W direction. -/
def phaseCoord (z : Phase) (d : Direction) : ℝ :=
  if d.1 then z.1 d.2 else z.2 d.2

/-- Each phase coordinate is dominated by the norm. -/
theorem norm_phaseCoord_le (z : Phase) (d : Direction) : ‖phaseCoord z d‖ ≤ ‖z‖ := by
  unfold phaseCoord
  split
  · exact (PiLp.norm_apply_le z.1 d.2).trans (norm_fst_le z)
  · exact (PiLp.norm_apply_le z.2 d.2).trans (norm_snd_le z)

/-- Reconstruction in the six coordinate directions at unit scale. -/
theorem sum_phaseCoord_smul_dir (z : Phase) :
    ∑ d : Direction, phaseCoord z d • dir 1 d = z := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  ext i <;> fin_cases i <;>
    simp [Fin.sum_univ_three, phaseCoord, dir, PiLp.add_apply, PiLp.smul_apply]

variable {n : ℕ}

/-- Expansion of a multilinear phase form in the commuting coordinates. -/
theorem phase_multilinear_expansion
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Phase) ℝ) (u : Fin n → Phase) :
    T u = ∑ I : Word n, (∏ i, phaseCoord (u i) (I i)) * T (dir 1 ∘ I) := by
  calc
    _ = T (fun i => ∑ d : Direction, phaseCoord (u i) d • dir 1 d) := by
      simp only [sum_phaseCoord_smul_dir]
    _ = _ := by
      rw [T.map_sum (α := fun _ => Direction)
        (fun i d => phaseCoord (u i) d • dir 1 d)]
      apply Finset.sum_congr rfl
      intro I _
      exact T.map_smul_univ (fun i => phaseCoord (u i) (I i)) (dir 1 ∘ I)

/-- The coefficient sum controls the Fréchet operator norm. -/
theorem norm_le_sum_word (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Phase) ℝ) :
    ‖T‖ ≤ ∑ I : Word n, ‖T (dir 1 ∘ I)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun u => ?_)
  rw [phase_multilinear_expansion T u, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_phaseCoord_le (u i) (I i)))
    (norm_nonneg _)

/-- A common bound for the mixed entries of one order gives a bound on the operator norm. -/
theorem norm_iteratedFDeriv_le_of_mixed {g : Phase → ℝ} {q : Phase} {A : ℝ}
    (h : ∀ I : Word n, |mixed I 1 g q| ≤ A) :
    ‖iteratedFDeriv ℝ n g q‖ ≤ 6 ^ n * A := by
  refine (norm_le_sum_word _).trans ?_
  have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset (Word n))
    (fun I => ‖iteratedFDeriv ℝ n g q (dir 1 ∘ I)‖) A
    (fun I _ => by rw [Real.norm_eq_abs]; exact h I)
  simpa only [Word, Direction, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, show (2 : ℝ) * 3 = 6 by norm_num] using hs

end Landau
