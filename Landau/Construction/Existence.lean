module

public import Landau.Approximation.Steps
public import Landau.Bernstein.Bootstrap
public import Landau.Limit.Equation

/-!
# Existence in moving coordinates

Section 3. The time horizon and spatial radius increase together. The
single smallness threshold obtained at order two works at all orders
and on all slabs. After compactness and passage to the limit this gives
the nonlinear solution of (2.1) with (3.1)–(3.2).
-/

@[expose] public section
noncomputable section

open Filter Set

namespace Landau

/-- Small-data existence for the untruncated nonlinear moving equation.
The threshold and the constants are independent of the amplitude. -/
theorem exists_controlled :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ g, Controlled ε C g := by
  obtain ⟨ε₀, hε₀, hs, C, hC, hb⟩ := uniform_approximation
  refine ⟨ε₀, hε₀, hs, C, hC, ?_⟩
  intro ε hε
  have ha (r : ℕ) : ∃ f, Approximation ε (r+1) (horizon (r+1)) f :=
    exists_approximation hε.1 (Nat.succ_pos _) (horizon_mem _)
  choose f hf using ha
  let X : Limit.Family ε C :=
    ⟨fun r => r+1, tendsto_add_atTop_nat 1, f, fun r => hb hε.2 (hf r)⟩
  obtain ⟨Y⟩ := X.extract
  exact ⟨Y.solution, Y.controlled⟩

end Landau
