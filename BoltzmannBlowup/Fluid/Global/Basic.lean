module

public import BoltzmannBlowup.Fluid.Capped.Basic
public import BoltzmannBlowup.Fluid.Renormalized.Basic

/-!
# Approximation for global continuation

Remark 4 (`sec:conclude`). We work from the strong trace as a new
initial datum. The cap tends to infinity along a subsequence. Kinetic
convergence on each fixed time slice and convergence of collision
frequencies in space-time are recorded separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

/-- Sequence of density-capped solutions for a fixed Knudsen number. -/
structure Approximation (ε : ℝ) (f : Vel → Vel → ℝ) (a : ℕ → ℝ) (F : ℕ → Gas) : Prop where
  /-- Positive scale. -/
  knudsen : 0 < ε
  /-- The density threshold increases without bound. -/
  threshold : Tendsto a atTop atTop
  /-- Finite relative entropy of the restart datum. -/
  entropy_integrable :
    Integrable (fun z : Phase => entropyTerm z.2 (f z.1 z.2)) (volume.prod volume)
  /-- Exact evolution with the capped frequency. -/
  solution : ∀ i, Capped.Solution ε (a i) (F i 0) (F i)
  /-- Spatial decay for each fixed approximant. -/
  spatial : ∀ i, Capped.Spatial (F i 0)
  /-- Uniform upper bound on the initial entropy. -/
  initial_entropy : ∀ i, entropy (F i 0) ≤ entropy f
  /-- Eventually the data agree on each bounded set. -/
  initial : ∀ R : ℝ, ∀ᶠ i in atTop, ∀ x v : Vel, ‖x‖ ≤ R → ‖v‖ ≤ R → F i 0 x v = f x v

/-- A measurable limit that agrees with the restarted datum at time zero. -/
structure Limit (f : Vel → Vel → ℝ) (F : ℕ → Gas) (G : Gas) : Prop where
  /-- A globally defined representative. -/
  measurable : Measurable (fun z : ℝ × Phase => G z.1 z.2.1 z.2.2)
  /-- Nonnegative representatives. -/
  nonnegative : ∀ t ≥ 0, ∀ x v, 0 ≤ G t x v
  /-- The new initial time is zero. -/
  initial : G 0 = f
  /-- Convergence on each time slice, with no exceptional times. -/
  slice : ∀ t ≥ 0, ∀ᵐ z : Phase ∂volume.prod volume,
    Tendsto (fun i => F i t z.1 z.2) atTop (𝓝 (G t z.1 z.2))

/-- Almost everywhere convergence of the frequency and the signed collision integral. -/
structure CollisionLimit (F : ℕ → Gas) (G : Gas) : Prop where
  /-- Convergence of the number density. -/
  density : ∀ U ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x,
    Tendsto (fun i => rho (F i) t x) atTop (𝓝 (rho G t x))
  /-- Convergence of the gain minus the loss. -/
  collision : ∀ U ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x, ∀ᵐ v,
    Tendsto (fun i => Q (F i t x) (F i t x) v) atTop (𝓝 (Q (G t x) (G t x) v))

end Global

end BoltzmannBlowup.Fluid
