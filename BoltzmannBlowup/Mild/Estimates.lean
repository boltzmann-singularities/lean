module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Exponents and iteration estimates

Section 2, `eq:chain`, `eq:angular`, `eq:map` and `eq:bounds`.
We check the powers, the summability thresholds, the discriminant in the
angular average and the quantitative fixed point argument. The norm bounds
for the collision operator and completeness of the chosen ball are inputs.
The uniqueness below applies only within that ball.

§2.3, `eq:map` (2.5). Main declarations `small_data_bounds`, `mild_iteration` and
`moment_iteration`.
-/

@[expose] public section

open Filter Topology NNReal

namespace BoltzmannBlowup.Estimates

/-- §2, hard spheres. Powers of the highest bounded derivative, the squared
Sobolev shell, and the two second moments, respectively. -/
theorem hard_sphere_exponents :
    let γ : ℝ := 1
    let a : ℝ := 1/3
    let β : ℝ := 1/24
    let q : ℝ := 9/10;
    -(3 + γ) + a * 12 = 0 ∧ -q + β * 12 < 0 ∧
    -3 - 2 * γ + a * (2 * 9 - 3) = 0 ∧ -2 * q + β * (2 * 9 - 3) = -47/40 ∧
    3 * a = 2 - γ ∧ q + 3 * β = 41/40 := by
  norm_num

/-- §2, constant kernel. The Sobolev shell already has a decaying power of R. -/
theorem constant_kernel_exponents :
    let γ : ℝ := 0
    let a : ℝ := 2/3
    let β : ℝ := 1/24
    let q : ℝ := 9/10;
    -(3 + γ) + a * 4 < 0 ∧ -q + β * 4 < 0 ∧
    -3 - 2 * γ + a * (2 * 3 - 3) = -1 ∧ -2 * q + β * (2 * 3 - 3) = -67/40 ∧
    3 * a = 2 - γ ∧ q + 3 * β = 41/40 := by
  norm_num

/-- §2. Dyadic comparison series after replacing log R by the shell
index. The hard-sphere Sobolev endpoint and both second moments converge,
whereas the collision frequency comparison series diverges. -/
theorem critical_series :
    Summable (fun n : ℕ => (n : ℝ) ^ (-47/40 : ℝ)) ∧
    Summable (fun n : ℕ => (n : ℝ) ^ (-41/40 : ℝ)) ∧
    ¬ Summable (fun n : ℕ => (n : ℝ) ^ (-9/10 : ℝ)) := by
  simp only [Real.summable_nat_rpow]
  norm_num

/-- §2, equation `eq:angular`. Here x and y are squared speeds and u is the dot
product. Substitute the two polarisation identities in the formula for b². -/
theorem angular_discriminant (x y u : ℝ) :
    ((1 + x + (1 + y)) / 2) ^ 2 -
      (x + y + 2 * u) * (x + y - 2 * u) / 4 = 1 + x + y + u ^ 2 := by
  ring

/-- §2. A common smallness condition gives both the self-map estimate and
a Lipschitz factor at most one half. Enlarge C to cover both inequalities. -/
theorem small_data_bounds {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hd₁ : d ≤ 1) (hCd : C * d ≤ 1/4) :
    d + C * d ^ 2 ≤ 2 * d ∧ C * (d + d ^ 2) ≤ 1/2 := by
  have hd₂ : d ^ 2 ≤ d := by nlinarith
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hCd hd, hd]
  · nlinarith only [mul_le_mul_of_nonneg_left hd₂ hC, hCd]

/-- §2. Take X to be the complete nonnegative ball of radius 2d, with
the weighted distance. The displayed estimate on the mild map suffices
for existence, uniqueness in X, and convergence of every iteration in X. -/
theorem mild_iteration {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (Φ : X → X) {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hd₁ : d ≤ 1) (hCd : C * d ≤ 1/4)
    (hLip : ∀ x y, dist (Φ x) (Φ y) ≤ C * (d + d ^ 2) * dist x y) :
    ∃ x, Φ x = x ∧ (∀ y, Φ y = y → y = x) ∧
      ∀ y, Tendsto (fun n : ℕ => Φ^[n] y) atTop (𝓝 x) := by
  let K : ℝ≥0 := ⟨C * (d + d ^ 2), mul_nonneg hC (add_nonneg hd (sq_nonneg d))⟩
  have hK : K < 1 := by
    change C * (d + d ^ 2) < 1
    exact lt_of_le_of_lt (small_data_bounds hC hd hd₁ hCd).2 (by norm_num)
  have hf : ContractingWith K Φ := ⟨hK, LipschitzWith.of_dist_le_mul hLip⟩
  exact ⟨hf.fixedPoint Φ, hf.fixedPoint_isFixedPt, fun _ hy => hf.fixedPoint_unique hy,
    hf.tendsto_iterate_fixedPoint⟩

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

end BoltzmannBlowup.Estimates
