module

public import BoltzmannBlowup.Fluid.Global.Basic
public import BoltzmannBlowup.Fluid.Averaging.Basic

/-!
# The comparison cost for two approximate trajectories

Remark 4 (`sec:conclude`). We work with the logarithm of one plus the
particle density. At fixed gain and collision frequency its right
hand side decreases as the particle density increases. On the set
where this comparison is inefficient we can instead use both absolute
normalised sources.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

/-- Absolute logarithmic source, before multiplying by ε⁻². -/
def logCost (a : ℝ) (f : Vel → ℝ) (v : Vel) : ℝ :=
  |Capped.factor a (mass f) * Q f f v| / (1 + f v)

/-- Upper bound on the increase of the distance of two logarithmic trajectories. -/
def cost (a b : ℝ) (f g : Vel → ℝ) (v : Vel) : ℝ :=
  min (logCost a f v + logCost b g v)
    (|Capped.factor a (mass f) * Qplus f f v - Capped.factor b (mass g) * Qplus g g v| +
     |Capped.factor a (mass f) * mass f - Capped.factor b (mass g) * mass g|)

/-- Logarithmic source integrated over a velocity ball. -/
def logBall (R a : ℝ) (f : Vel → ℝ) :=
  ∫ v, logCost a f v ∂Averaging.BV R

/-- Comparison integrated over a velocity ball. -/
def costBall (R a b : ℝ) (f g : Vel → ℝ) :=
  ∫ v, cost a b f g v ∂Averaging.BV R

/-- Spacetime bound on the normalised comparison. The radius in
position can exceed the one in velocity for estimates along a flight. -/
def comparisonCost (U R V a b : ℝ) (F G : Gas) :=
  ∫ z, costBall V a b (F z.1 z.2) (G z.1 z.2) ∂Averaging.box U R

/-- On any fixed box, each subsequence contains a further subsequence
whose pairwise comparison costs are as small as prescribed. -/
def CompactCosts (a : ℕ → ℝ) (F : ℕ → Gas) : Prop :=
  ∀ U R V η : ℝ, 0 < U → 0 < R → 0 < V → 0 < η → ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      comparisonCost U R V (a (σ (τ i))) (a (σ (τ j))) (F (σ (τ i))) (F (σ (τ j))) ≤ η

end Global

end BoltzmannBlowup.Fluid
