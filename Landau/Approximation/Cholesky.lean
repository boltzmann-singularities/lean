module

public import Landau.Linear.Calculus
public import Landau.Operators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Smooth factorisation of the diffusion matrix

In §3.1 (`eq:delay`) we need three smooth columns whose outer products
sum to the uncut diffusion matrix. We use the lower triangular Cholesky
factor in place of the positive square root. Positive definiteness makes
all three pivots strictly positive at every point. There is no need for
a common positive lower bound on the eigenvalues.
-/

@[expose] public section

noncomputable section
open Set
open Landau.Linear (SpatiallySmooth)

namespace Landau.Approximation

/-- The second pivot after eliminating the first coordinate. -/
def pivotOne (A : Mat) : ℝ := A 1 1 - A 1 0 ^ 2 / A 0 0

/-- Remaining off-diagonal entry after eliminating the first coordinate. -/
def residualEntry (A : Mat) : ℝ := A 2 1 - A 1 0 * A 2 0 / A 0 0

/-- The last pivot after eliminating the first two coordinates. -/
def pivotTwo (A : Mat) : ℝ :=
  A 2 2 - A 2 0 ^ 2 / A 0 0 - residualEntry A ^ 2 / pivotOne A

/-- The triangular factor of the uncut diffusion in §3.1. -/
def cholesky (A : Mat) : Mat :=
  !![Real.sqrt (A 0 0), 0, 0;
    A 1 0 / Real.sqrt (A 0 0), Real.sqrt (pivotOne A), 0;
    A 2 0 / Real.sqrt (A 0 0), residualEntry A / Real.sqrt (pivotOne A),
      Real.sqrt (pivotTwo A)]

variable {A : Mat}

private theorem symm_entry (hA : A.PosDef) (i j : Fin 3) : A i j = A j i := by
  simpa using hA.isHermitian.apply j i

/-- Positivity of the second pivot from the leading two-by-two principal minor. -/
theorem pivotOne_pos (hA : A.PosDef) : 0 < pivotOne A := by
  have h := (hA.submatrix (Fin.castSucc_injective 2)).det_pos
  rw [Matrix.det_fin_two] at h
  change 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0 at h
  rw [symm_entry hA 0 1] at h
  have h₀ : 0 < A 0 0 := hA.diag_pos
  unfold pivotOne
  exact sub_pos.mpr ((div_lt_iff₀ h₀).mpr (by linarith only [h]))

/-- The determinant is the product of the pivots. -/
theorem det_eq_pivots (hA : A.PosDef) : A.det = A 0 0 * pivotOne A * pivotTwo A := by
  have h₀ : 0 < A 0 0 := hA.diag_pos
  have h₁ := pivotOne_pos hA
  rw [Matrix.det_fin_three, symm_entry hA 0 1, symm_entry hA 0 2, symm_entry hA 1 2,
    pivotTwo, mul_sub, mul_assoc _ (pivotOne A) (_ / pivotOne A),
    mul_div_cancel₀ _ h₁.ne', pivotOne, residualEntry]
  field_simp
  ring

/-- Positivity of the last pivot from the determinant. -/
theorem pivotTwo_pos (hA : A.PosDef) : 0 < pivotTwo A := by
  have h := hA.det_pos
  rw [det_eq_pivots hA] at h
  exact pos_of_mul_pos_right h (mul_pos hA.diag_pos (pivotOne_pos hA)).le

private theorem div_sqrt_mul {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    u / Real.sqrt d * (v / Real.sqrt d) = u * v / d := by
  rw [div_mul_div_comm, Real.mul_self_sqrt hd.le]

/-- The sum of the three outer products is the original matrix. -/
theorem cholesky_sum (hA : A.PosDef) (i j : Fin 3) :
    ∑ l, cholesky A i l * cholesky A j l = A i j := by
  have h₀ : 0 < A 0 0 := hA.diag_pos
  have h₁ := pivotOne_pos hA
  have h₂ := pivotTwo_pos hA
  have hs₀ := Real.sqrt_ne_zero'.mpr h₀
  have hs₁ := Real.sqrt_ne_zero'.mpr h₁
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, cholesky, Real.mul_self_sqrt h₀.le, Real.mul_self_sqrt h₁.le,
      Real.mul_self_sqrt h₂.le, mul_div_cancel₀ _ hs₀, mul_div_cancel₀ _ hs₁,
      div_mul_cancel₀ _ hs₀, div_mul_cancel₀ _ hs₁, div_sqrt_mul h₀, div_sqrt_mul h₁,
      symm_entry hA 0 1, symm_entry hA 0 2, symm_entry hA 1 2]
  all_goals simp only [pivotTwo, residualEntry, pivotOne]
  all_goals ring

/-- Along a spatially smooth positive definite family, each entry of
the Cholesky factor remains spatially smooth with jointly continuous
derivatives. -/
theorem cholesky_smooth {a b : ℝ} {M : ℝ → Phase → Mat}
    (hs : ∀ i j, SpatiallySmooth a b (fun t q => M t q i j))
    (hp : ∀ t ∈ Icc a b, ∀ q, (M t q).PosDef) (i j : Fin 3) :
    SpatiallySmooth a b (fun t q => cholesky (M t q) i j) := by
  have hp₀ : ∀ t ∈ Icc a b, ∀ q, 0 < M t q 0 0 := fun t ht q => (hp t ht q).diag_pos
  have hp₁ := fun t ht q => pivotOne_pos (hp t ht q)
  have hp₂ := fun t ht q => pivotTwo_pos (hp t ht q)
  have hn₀ := fun t ht q => (hp₀ t ht q).ne'
  have hn₁ := fun t ht q => (hp₁ t ht q).ne'
  have hr₀ := fun t ht q => Real.sqrt_ne_zero'.mpr (hp₀ t ht q)
  have hr₁ := fun t ht q => Real.sqrt_ne_zero'.mpr (hp₁ t ht q)
  have h₁ : SpatiallySmooth a b (fun t q => pivotOne (M t q)) :=
    (hs 1 1).sub (((hs 1 0).pow 2).div (hs 0 0) hn₀)
  have he : SpatiallySmooth a b (fun t q => residualEntry (M t q)) :=
    (hs 2 1).sub (((hs 1 0).mul (hs 2 0)).div (hs 0 0) hn₀)
  have h₂ : SpatiallySmooth a b (fun t q => pivotTwo (M t q)) :=
    ((hs 2 2).sub (((hs 2 0).pow 2).div (hs 0 0) hn₀)).sub ((he.pow 2).div h₁ hn₁)
  fin_cases i <;> fin_cases j
  · exact (hs 0 0).sqrt hp₀
  · exact .const 0
  · exact .const 0
  · exact (hs 1 0).div ((hs 0 0).sqrt hp₀) hr₀
  · exact h₁.sqrt hp₁
  · exact .const 0
  · exact (hs 2 0).div ((hs 0 0).sqrt hp₀) hr₀
  · exact he.div (h₁.sqrt hp₁) hr₁
  · exact h₂.sqrt hp₂

end Landau.Approximation
