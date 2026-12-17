module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Hermite factors for the tilted Gaussian

In §2, `eq:fast` (2.3), the polynomials are specified by their three-term
recurrence. We work directly with the corresponding polynomial functions.
`hasDerivAt_hermite` is the lowering formula, `hermite_step` gives the
positive ratio estimate and `abs_hermite_le` controls arbitrary inputs.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

/-- The functions P₀, P₁, … in the normalisation of `eq:fast`. -/
def hermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, b => b
  | j + 2, b => b * hermite (j + 1) b - 2 * ((j : ℝ) + 1) * hermite j b

/-- The order-zero polynomial. -/
@[simp] theorem hermite_zero (b : ℝ) : hermite 0 b = 1 := rfl

/-- The order-one polynomial. -/
@[simp] theorem hermite_one (b : ℝ) : hermite 1 b = b := rfl

/-- Recurrence in a form valid also at j = 0. -/
theorem hermite_succ (j : ℕ) (b : ℝ) :
    hermite (j + 1) b = b * hermite j b - 2 * j * hermite (j - 1) b := by
  cases j with
  | zero => simp
  | succ j => simp only [Nat.cast_succ, Nat.succ_sub_one]; rfl

/-- Differentiating a Hermite factor lowers the index by one. -/
theorem hasDerivAt_hermite (j : ℕ) (b : ℝ) :
    HasDerivAt (hermite j) ((j : ℝ) * hermite (j - 1) b) b := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero, zero_mul]; exact hasDerivAt_const b (1 : ℝ)
  | one => rw [Nat.cast_one, Nat.sub_self, hermite_zero, one_mul]; exact hasDerivAt_id' b
  | more j hj hj' =>
    refine (((hasDerivAt_id' b).mul hj').sub (hj.const_mul (2 * ((j : ℝ) + 1)))).congr_deriv ?_
    rw [show j + 2 - 1 = j + 1 by rfl]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [hermite_succ j]
    ring

/-- The positive ratio estimate of §2 holds also at the square threshold. -/
theorem hermite_step (j : ℕ) {b : ℝ} (hb : 0 < b) (hj : 8 * (j : ℝ) ≤ b ^ 2) :
    0 < hermite j b ∧ b / 2 * hermite j b ≤ hermite (j + 1) b := by
  induction j with
  | zero => change 0 < (1 : ℝ) ∧ b / 2 * 1 ≤ b; constructor <;> linarith
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    obtain ⟨hpos, hstep⟩ := ih (by linarith)
    refine ⟨lt_of_lt_of_le (by positivity) hstep, ?_⟩
    rw [hermite_succ (j+1), Nat.add_sub_cancel, Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right hj hpos.le,
      mul_le_mul_of_nonneg_left hstep hb.le]

/-- Quantitative lower bound, including the order-zero case. -/
theorem pow_le_hermite (j : ℕ) {b : ℝ} (hb : 0 < b) (hj : 8 * (j : ℝ) ≤ b ^ 2) :
    (b / 2) ^ j ≤ hermite j b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    have hj' : 8 * (j : ℝ) ≤ b ^ 2 := by linarith
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih hj') (by positivity)).trans (hermite_step j hb hj').2

/-- On the part of the tail with b ≥ 2 no loss depending on the order is needed. -/
theorem one_le_hermite (j : ℕ) {b : ℝ} (hb : 2 ≤ b) (hj : 8 * (j : ℝ) ≤ b ^ 2) :
    1 ≤ hermite j b :=
  (one_le_pow₀ (show 1 ≤ b / 2 by linarith)).trans (pow_le_hermite j (by linarith) hj)

/-- A polynomial growth estimate, using a common majorant for the recurrence. -/
theorem abs_hermite_le (j : ℕ) (b : ℝ) {B : ℝ} (hB : |b| + 2 * j + 1 ≤ B) :
    |hermite j b| ≤ B ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => rw [hermite_one, pow_one]; push_cast at hB; linarith
  | more j hj hj' =>
    push_cast at hB
    have hB' : 1 ≤ B := by linarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) j]
    have hl : |hermite j b| ≤ B ^ (j + 1) :=
      (hj (by linarith)).trans (pow_le_pow_right₀ hB' (Nat.le_succ j))
    have hu : |hermite (j + 1) b| ≤ B ^ (j + 1) := hj' (by push_cast; linarith)
    rw [hermite_succ (j + 1), Nat.add_sub_cancel, Nat.cast_succ]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2 * ((j : ℝ) + 1) by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg b))
      (mul_le_mul_of_nonneg_left hl (by positivity))).trans ?_
    rw [← add_mul, pow_succ' B (j + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

end Boltzmann.Fast
