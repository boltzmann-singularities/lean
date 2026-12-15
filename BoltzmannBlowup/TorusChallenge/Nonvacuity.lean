module

public import BoltzmannBlowup.TorusChallenge.Main
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Witnesses for the hypotheses of the periodic challenge

These checks supplement `theo:main`, (1.5) (`eq:sob`) and the endpoint bound
`χ f ∈ C([0,2], H⁴)`. `torusChallenge_exists_cutoff` gives a cutoff in the
sense of the challenge, a Euclidean bump in velocity which is constant in
position, so the clauses quantified over cutoffs are not vacuous. The solution
of Theorem 1 belongs to its own uniqueness class on every slab by
`torusChallenge_solution_conservativeMild`, and its datum is not identically
zero by `torusChallenge_initialDatum_pos`.
-/

@[expose] public section

open BoltzmannBlowupTorusChallenge Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace BoltzmannBlowup

/-- A cutoff in the sense of (1.5): periodic (constant) in position, compactly
supported in velocity and equal to one near the phase origin. -/
theorem torusChallenge_exists_cutoff : ∃ χ : Vel → Vel → ℝ, Cutoff χ := by
  let c : ContDiffBump (0 : Vel) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun _ v => c v, c.contDiff.comp contDiff_snd, fun _ _ _ => rfl,
    ⟨2, fun _ v hv => c.zero_of_le_dist ?_⟩, ⟨1, one_pos, fun _ v _ hv => c.one_of_mem_closedBall ?_⟩⟩
  · rw [dist_zero_right]
    exact hv.le
  · rw [mem_closedBall, dist_zero_right]
    exact hv.le

/-- The solution of the challenge theorem is a conservative mild solution on every
slab `[0,T]`, so the uniqueness clause compares it with a nonempty class. -/
theorem torusChallenge_solution_conservativeMild :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ d : ℝ, 0 < d → d ≤ ε₀ →
      ∃ f : Gas, ∀ T : ℝ, 0 ≤ T → ConservativeMild d T f := by
  obtain ⟨ε₀, hε₀, _C, _C_T, h⟩ := torus_challenge_statement
  refine ⟨ε₀, hε₀, fun d hd hs => ?_⟩
  obtain ⟨-, -, -, -, -, f, -, -, -, hf, -⟩ := h d hd hs
  exact ⟨f, hf⟩

/-- The datum (1.2) is strictly positive at every phase point, so the
`tsum` in `initialDatum` is a convergent lattice sum and not the default value. -/
theorem torusChallenge_initialDatum_pos :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ d : ℝ, 0 < d → d ≤ ε₀ → ∀ x v : Vel, 0 < initialDatum d x v := by
  obtain ⟨ε₀, hε₀, _C, _C_T, h⟩ := torus_challenge_statement
  exact ⟨ε₀, hε₀, fun d hd hs => (h d hd hs).1⟩

end BoltzmannBlowup
