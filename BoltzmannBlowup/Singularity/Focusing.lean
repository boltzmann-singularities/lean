module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.ByContra

/-!
# Divergence criterion

A scalar test for focusing. The observable may be evaluated at a moving
point. The lower bound and the collapse of the scale must hold along the
same filter. A subsequence gives a subsequential conclusion only.

§2.6, `eq:sing` (1.3). Main declarations `tendsto_atTop_of_scaled_lower` and
`no_eventual_uniform_bound`.
-/

@[expose] public section

open Filter Topology

namespace BoltzmannBlowup

/-- A fixed positive lower bound after rescaling forces divergence. -/
theorem tendsto_atTop_of_scaled_lower {ι : Type*} {l : Filter ι}
    {scale observable : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto scale l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < scale i)
    (hlower : ∀ᶠ i in l, c ≤ scale i * observable i) :
    Tendsto observable l atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hM : Tendsto (fun i => scale i * M) l (𝓝 0) := by
    simpa only [zero_mul] using hscale.mul_const M
  filter_upwards [hM.eventually (gt_mem_nhds hc), hpos, hlower] with i hi hp hb
  by_contra! h
  exact (not_lt_of_ge hb) ((mul_lt_mul_of_pos_left h hp).trans hi)

/-- Divergence along a path excludes an eventual uniform bound.
The path need not be continuous or converge in space. -/
theorem no_eventual_uniform_bound {ι X : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → X → ℝ} {path : ι → X}
    (h : Tendsto (fun i => u i (path i)) l atTop) :
    ¬ ∃ M : ℝ, ∀ᶠ i in l, ∀ x, u i x ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨i, hi, hbound⟩ := ((h.eventually (eventually_gt_atTop M)).and hM).exists
  exact (not_lt_of_ge (hbound (path i))) hi

end BoltzmannBlowup
