module

public import BoltzmannSoft.Characteristics.Constants

/-!
# Explicit small-data condition in Theorem 1

The common smallness bound used in §2.2 (`eq:map`, (2.4)) is uniform
over the angular kernels. The line estimate is fixed at the exponent
κ from §2.1. Its time cost is independent of the endpoint when γ > −2.
The smallness margin also closes the iteration for the second moments.

Main declarations `threshold`, `threshold_pos`, `iteration_bounds`, `moment_iteration`.
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft.SmallData

/-- Uniform cost of each of the two integrated terms in (2.1). -/
def lineConstant (k : Kernel) : ℝ := lineBound k.γ k.T (kappa k)

/-- The bound on every admissible kernel is positive. -/
theorem lineConstant_pos (k : Kernel) : 0 < lineConstant k :=
  lineBound_pos k

/-- The amplitude threshold ε₀, uniform in the angular kernel. -/
def threshold (k : Kernel) : ℝ := (1 / 16) / lineConstant k

/-- The admissible amplitude interval is nonempty. -/
theorem threshold_pos (k : Kernel) : 0 < threshold k :=
  div_pos (by norm_num) (lineConstant_pos k)

/-- The same threshold works for all time in the less singular range. -/
theorem threshold_global {k l : Kernel} (h : -2 < k.γ) (he : k.γ = l.γ) :
    threshold k = threshold l := by
  simp only [threshold, lineConstant, lineBound, lineTimeCost, kappa, degree, ← he, ite_eq_left h]

/-- Any amplitude up to the threshold costs at most 1/16 per line. -/
theorem threshold_smallness {k : Kernel} {ε : ℝ} (hε : ε ≤ threshold k) :
    lineConstant k * ε ≤ 1/16 := by
  rw [mul_comm]
  exact (le_div_iff₀ (lineConstant_pos k)).mp hε

/-- Both image bounds put the iterates back in the ball of radius 2ε.
The positive and signed maps have Lipschitz bounds at most 21/64 and
1/2 respectively. The last estimate controls the moment and gain
remainder recurrences alike. -/
theorem iteration_bounds {k : Kernel} {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ threshold k) :
    ε + 4 * lineConstant k * ε ^ 2 ≤ 2 * ε ∧
    ε + 8 * lineConstant k * ε ^ 2 ≤ 2 * ε ∧
    5 * lineConstant k * ε + 4 * lineConstant k ^ 2 * ε ^ 2 ≤ 21/64 ∧
    8 * lineConstant k * ε ≤ 1/2 ∧ 2 * lineConstant k * ε ≤ 1/8 := by
  have h := threshold_smallness hε
  have hm := mul_le_mul_of_nonneg_right h h₀.le
  have hs := pow_le_pow_left₀ (show 0 ≤ lineConstant k * ε by exact mul_nonneg (lineConstant_pos k).le h₀.le) h 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hm, h₀]
  · nlinarith only [hm, h₀]
  · rw [mul_pow] at hs
    nlinarith only [h, hs]
  · linarith only [h]
  · linarith only [h]

/-- §2, moments. The recurrence along free trajectories is uniform in the
iteration index. A is real-valued, so finiteness at each step is required. -/
theorem moment_iteration (A : ℕ → ℝ) {M k : ℝ} (hM : 0 ≤ M)
    (hk : 0 ≤ k) (hk₁ : k ≤ 1/2) (h₀ : A 0 = 0)
    (hstep : ∀ n, A (n + 1) ≤ M + k * A n) (n : ℕ) : A n ≤ 2 * M := by
  induction n with
  | zero => rw [h₀]; linarith
  | succ n ih =>
    refine (hstep n).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left ih hk, mul_le_mul_of_nonneg_right hk₁ hM]

/-- A finite moment recurrence with the chosen coefficient stays
uniformly bounded at every iteration. -/
theorem uniform_moments {k : Kernel} {ε M : ℝ} (h₀ : 0 < ε) (hε : ε ≤ threshold k)
    (hM : 0 ≤ M) (A : ℕ → ℝ) (hA : A 0 = 0)
    (hs : ∀ n, A (n + 1) ≤ M + 2 * lineConstant k * ε * A n) (n : ℕ) :
    A n ≤ 2 * M := by
  refine moment_iteration A (k := 2 * lineConstant k * ε) hM ?_ ?_ hA hs n
  · have h := lineConstant_pos k
    positivity
  · exact (iteration_bounds h₀ hε).2.2.2.2.trans (by norm_num)

end BoltzmannSoft.SmallData
