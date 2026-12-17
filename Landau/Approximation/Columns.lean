module

public import Landau.Approximation.Cholesky
public import Landau.Construction.Delay
public import Landau.Linear.Forced

/-!
# Columns and source term of a delayed step

In §3.1 (`eq:delay`), applying the Cholesky decomposition before multiplying
by χ makes the columns smooth even at the boundary of the cut-off. The
columns act by two derivatives with their coefficients held fixed.
-/

@[expose] public section

noncomputable section
open Set
open Landau.Linear (SpatiallySmooth)

namespace Landau.Approximation

/-- The columns of the factor in phase space, including the amplitude
and cut-off. The direction Y always uses the current time. -/
def columns (ε : ℝ) (n : ℕ) (A : ℝ → Phase → Mat) (l : Fin 3) (t : ℝ) (q : Phase) :
    Phase :=
  (Real.sqrt ε * cutoff n q) • ∑ i, cholesky (A t q) i l • yDir (1 - t) i

/-- The source in a linear step with prescribed delayed input h. -/
def reaction (ε : ℝ) (n : ℕ) (h : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  ε * (8 * Real.pi * cutoff n q ^ 2 * h t q ^ 2)

variable {a b ε : ℝ} {n : ℕ} {A : ℝ → Phase → Mat} {h : ℝ → Phase → ℝ}

/-- Expansion of a bilinear form in Cholesky columns. -/
theorem contract {M : Mat} (hM : M.PosDef) (B : Phase →L[ℝ] Phase →L[ℝ] ℝ)
    (v : Fin 3 → Phase) (w : ℝ) :
    (∑ l, B (w • ∑ i, cholesky M i l • v i) (w • ∑ j, cholesky M j l • v j)) =
    w ^ 2 * ∑ i, ∑ j, M i j * B (v i) (v j) := by
  have he (l : Fin 3) :
      B (w • ∑ i, cholesky M i l • v i) (w • ∑ j, cholesky M j l • v j) =
      w ^ 2 * ∑ i, ∑ j, cholesky M i l * cholesky M j l * B (v i) (v j) := by
    simp only [map_smul, map_sum, sum_apply,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, cholesky_sum hM]

/-- Identification of the nondivergence form, pointwise and without
any differentiability conditions on the columns. -/
theorem diffusion_columns (hε : 0 ≤ ε) (n : ℕ) (g : Phase → ℝ) (t : ℝ) (q : Phase)
    (hp : (A t q).PosDef) :
    Linear.diffusion (fun l => columns ε n A l t q) g q =
      ε * diffuse (1 - t) (cutoff n q ^ 2 • A t q) g q := by
  simp only [Linear.diffusion, ← Linear.second_eq_iterated, Linear.second, columns]
  rw [contract hp, mul_pow, Real.sq_sqrt hε]
  simp only [diffuse, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Joint spatial regularity of the columns. -/
theorem columns_smooth (ε : ℝ) (n : ℕ)
    (hs : ∀ i j, SpatiallySmooth a b (fun t q => A t q i j))
    (hp : ∀ t ∈ Icc a b, ∀ q, (A t q).PosDef) (l : Fin 3) :
    SpatiallySmooth a b (columns ε n A l) := by
  have hχ : SpatiallySmooth a b (fun _ => cutoff n) := .of_contDiff (cutoff_smooth n)
  have hY (i : Fin 3) : SpatiallySmooth a b (fun t (_ : Phase) => yDir (1 - t) i) :=
    .spatial_const (by unfold yDir; fun_prop)
  exact ((SpatiallySmooth.const (Real.sqrt ε)).mul hχ).smul
    (SpatiallySmooth.sum _ fun i _ => (cholesky_smooth hs hp i l).smul (hY i))

/-- Joint spatial regularity of the reaction term. -/
theorem reaction_smooth (ε : ℝ) (n : ℕ) (hs : SpatiallySmooth a b h) :
    SpatiallySmooth a b (reaction ε n h) := by
  have hχ : SpatiallySmooth a b (fun _ => cutoff n) := .of_contDiff (cutoff_smooth n)
  exact (SpatiallySmooth.const ε).mul
    (((SpatiallySmooth.const (8 * Real.pi)).mul (hχ.pow 2)).mul (hs.pow 2))

/-- The cut-off forces all coefficients to vanish pointwise. -/
theorem coefficients_zero (ε : ℝ) (A : ℝ → Phase → Mat) (h : ℝ → Phase → ℝ)
    (t : ℝ) {q : Phase} (hq : cutoff n q = 0) :
    reaction ε n h t q = 0 ∧ ∀ l, columns ε n A l t q = 0 := by
  simp [reaction, columns, hq]

end Landau.Approximation
