module

public import Boltzmann.Derivatives

/-!
# The two quantitative clauses of the main theorem

For Theorem 1 (`theo:main`) (ii), `PhaseRegular` requires actual differentiability
in time and phase and joint continuity of all the stated derivatives.
`Approximation` keeps the constants separate from the amplitude and
the truncation so that one family of constants can control every solution.
For (iii), `Blowup` has one neighbourhood of zero in u for the entire
closed phase ball. The neighbourhood may depend on the amplitude.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped ContDiff

/-- Joint smoothness away from the focus, with one-sided derivatives at 0 and 2. -/
def SmoothOffFocus (f : Gas) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)
    ((Icc (0 : ℝ) 2 \ {1}) ×ˢ univ)

/-- Closed-slab mixed regularity in `theo:main` (ii). -/
structure PhaseRegular (k : ℕ) (f : Gas) : Prop where
  /-- The derivatives in time really exist, also at the focus. -/
  time : ∀ x v, ContDiffOn ℝ k (fun t => f t x v) (Icc 0 2)
  /-- Each of those time derivatives is smooth in both phase variables. -/
  phase : ∀ i ≤ k, ∀ t ∈ Icc (0 : ℝ) 2,
    ContDiff ℝ ∞ (fun z : Vel × Vel => slabD i f t z.1 z.2)
  /-- Joint continuity in all variables. -/
  joint : ∀ i ≤ k, ∀ j : ℕ,
    ContinuousOn (fun z : ℝ × Vel × Vel => phaseD j (slabD i f) z.1 z.2.1 z.2.2)
      (Icc (0 : ℝ) 2 ×ˢ univ)

/-- The uniform nonlinear error and solution bound in `eq:approx`.
The comparison profile g may also be a truncated free profile. -/
def Approximation (p ε : ℝ) (k : ℕ) (C : ℕ → ℝ) (f g : Gas) : Prop :=
  ∀ i ≤ k, ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v : Vel,
    ‖phaseD j (slabD i f) t x v‖ + ε⁻¹ * ‖phaseD j (slabD i (f - g)) t x v‖ ≤
      C j * ε * bracket v ^ i * W p t x v

/-- The signed two-sided estimate in `eq:blow`. -/
def Blowup (a : ℝ) (n k : ℕ) (ε δ c C : ℝ) (f : Gas) : Prop :=
  ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
    c * ε ^ 2 * rate a n u ≤ -timeD (k + 1) f (1 - u) x v ∧
    -timeD (k + 1) f (1 - u) x v ≤ C * ε ^ 2 * rate a n u

variable {f g : Gas} {p ε : ℝ} {K : ℕ} {C : ℕ → ℝ}

/-- Restriction at an interior point of the slab does not alter the time derivative. -/
theorem PhaseRegular.slabD_eq (h : PhaseRegular K f) {i : ℕ} (hi : i ≤ K)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) (x v : Vel) :
    slabD i f t x v = timeD i f t x v := by
  apply slabD_eq_timeD (Ioo_subset_Icc_self ht)
  exact ((h.time x v).contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le (by exact_mod_cast hi)

/-- The two summands in the estimate control the solution and the error separately. -/
theorem Approximation.bounds (h : Approximation p ε K C f g) (hε : 0 < ε) {i : ℕ}
    (hi : i ≤ K) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    ‖phaseD j (slabD i f) t x v‖ ≤ C j * ε * bracket v ^ i * W p t x v ∧
    ‖phaseD j (slabD i (f - g)) t x v‖ ≤ C j * ε ^ 2 * bracket v ^ i * W p t x v := by
  have h₁ := h i hi j t ht x v
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hε).le (norm_nonneg _))).trans h₁, ?_⟩
  have h₂ := (le_add_of_nonneg_left (norm_nonneg _)).trans h₁
  exact ((inv_mul_le_iff₀ hε).mp h₂).trans_eq (by ring)

end Boltzmann
