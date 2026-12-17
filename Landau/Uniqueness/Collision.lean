module

public import Landau.Uniqueness.Slab

/-!
# The difference of two collision operators at contact

Section 4.1. At a maximum of σ(h − f) − bP the term with A[h] applied
to h − f is bounded above by b times A[h] applied to P. The error
matrix A[h] − A[f] acts only on the known reference solution f.
Estimate `eq:kernel` pays for the velocity Hessians in both terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace Landau.Uniqueness

variable {ε T A t σ b : ℝ} {h f : Gas} {x v : Vel}

/-- A permissible exponential rate in the comparison on the slab. -/
def exponent (A : ℝ) : ℝ := 1 + 9 * A ^ 3 + 18 * A ^ 2 + 32 * π * A

/-- The barrier grows for positive A. -/
theorem exponent_pos (hA : 0 < A) : 0 < exponent A := by
  unfold exponent
  positivity

private theorem finite_sub {H F : Vel → ℝ} (hH : FiniteCollision H v)
    (hF : FiniteCollision F v) : FiniteCollision (H - F) v := by
  intro i j
  simpa only [Pi.sub_apply, mul_sub] using (hH i j).sub' (hF i j)

private theorem matrix_sub {H F : Vel → ℝ} (hH : FiniteCollision H v)
    (hF : FiniteCollision F v) :
    collisionMatrix (H - F) v = collisionMatrix H v - collisionMatrix F v := by
  ext i j
  simp only [collisionMatrix, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub]
  exact integral_sub (hH i j) (hF i j)

private theorem reaction_le {H F P : ℝ}
    (hh : H ≤ A * P) (hf : F ≤ A * P) (h₀ : 0 ≤ H) (f₀ : 0 ≤ F)
    (hp : P ≤ 1) (hA : 0 < A) (hσ : |σ| = 1) (hd : |H - F| ≤ 2 * b * P) :
    σ * (8 * π * H ^ 2 - 8 * π * F ^ 2) ≤ 8 * π * (2 * b * P) * (2 * A) := by
  have hsum := add_nonneg h₀ f₀
  have hsum' : H + F ≤ 2 * A := by linarith [mul_le_of_le_one_right hA.le hp]
  rw [show σ * (8 * π * H ^ 2 - 8 * π * F ^ 2) = 8 * π * (σ * (H - F)) * (H + F) by ring]
  have hs : σ * (H - F) ≤ 2 * b * P :=
    (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hd)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hsum' hsum
    (mul_nonneg (by positivity) ((abs_nonneg _).trans hd))

namespace Slab

variable (S : Slab ε T A h f)
include S

/-- The two-derivative bound for the matrix of any signed velocity input
dominated by a multiple of the comparison function. -/
theorem entry {H : Vel → ℝ} {M : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hM : 0 ≤ M)
    (hi : FiniteCollision H v) (hH : ∀ w, |H w| ≤ M * profile t x w)
    (i j : Fin 3) :
    |collisionMatrix H v i j| * lam (1 - t) (x + (1 - t) • v) v ^ 2 ≤ M * A := by
  have hs := remaining (before S.time ht)
  have he : |collisionMatrix H v i j| ≤ M * potential (1 - t) (x + (1 - t) • v) v := by
    rw [potential_eq_partner, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hi i j).abs
      ((coulomb_partner_integrable hs.1 x v).const_mul M) ?_)
    intro w
    simp only [abs_mul]
    exact (mul_le_mul (abs_K_le_inv _ _ _) (hH w) (abs_nonneg _) (by positivity)).trans_eq
      (mul_left_comm _ _ _)
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm (potential _ _ _)]
  exact mul_le_mul_of_nonneg_left (S.kernel _ ht _ _) hM

/-- At a velocity maximum of the signed error minus the barrier, the collision
difference is strictly dominated by the material derivative of the barrier. -/
theorem collision_lt (ht : t ∈ Icc (0 : ℝ) T) (hb : 0 < b) (hσ : |σ| = 1)
    (hd : ∀ w, |h t x w - f t x w| ≤ 2 * b * profile t x w)
    (hmax : ∀ w, σ * (h t x w - f t x w) - b * profile t x w ≤
      σ * (h t x v - f t x v) - b * profile t x v) :
    σ * (collision (h t x) v - collision (f t x) v) < exponent A * b * profile t x v := by
  rcases ht.1.eq_or_lt with h₀ | hpos
  · subst t
    have he : h 0 x = f 0 x :=
      funext fun w => (S.left.datum_eq x w).trans (S.right.datum_eq x w).symm
    rw [he, sub_self, mul_zero]
    exact mul_pos (mul_pos (exponent_pos S.pos) hb) (profile_pos _ _ _)
  have ht' := before S.time ht
  have hn : 0 ≤ h t x := S.left.nonneg _ ht' x
  have fn : 0 ≤ f t x := S.right.nonneg _ ht' x
  have hi := S.left.finiteCollision ht' x v
  have fi := S.right.equation.1 _ ht' x v
  have hh := S.left.velocity _ ⟨hpos, ht'.2⟩ x
  have hf := S.right.velocity _ ht' x
  have hv : ∀ w, |h t x w| ≤ A * profile t x w :=
    fun w => by rw [abs_of_nonneg (hn w)]; exact S.left_le _ ht x w
  have hpos := mul_pos S.pos (profile_pos t x v)
  have hbase := abs_applyMatrix_le hpos.le (S.entry ht S.pos.le hi hv) (S.base _ ht x v)
  have hdiff := abs_applyMatrix_le hpos.le
    (S.entry ht (by positivity : 0 ≤ 2 * b) (finite_sub hi fi) hd) (S.reference _ ht x v)
  rw [matrix_sub hi fi, applyMatrix_sub_left] at hdiff
  have hm := applyMatrix_at_contact (collisionMatrix_posSemidef hi hn)
    hh hf (profile_velocity _ _) σ b hmax
  have h₁ := hm.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbase) hb.le)
  have h₂ : σ * (applyMatrix (collisionMatrix (h t x) v) (f t x) v -
        applyMatrix (collisionMatrix (f t x) v) (f t x) v) ≤
      9 * (2 * b * A * (A * profile t x v)) :=
    (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hdiff)
  have h₃ := reaction_le (S.left_le _ ht x v) (S.right_le _ ht x v) (hn v) (fn v)
    (profile_le_one _ _ _) S.pos hσ (hd v)
  rw [collision_eq, collision_eq, exponent]
  linarith only [h₁, h₂, h₃, mul_pos hb (profile_pos t x v)]

end Slab
end Landau.Uniqueness
