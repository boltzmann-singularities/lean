module

public import BoltzmannBlowup.Fluid.Thermal.Basic

/-!
# Regular families for the exact thermal preparation

The Maxwellian data in `sec:regular` may have temperature below
one, so their Gaussian lower bound involves an exponent depending
on the data. The upper estimate retains the square-root Maxwellian
weight. The uniform estimates here concern a fixed Knudsen number
and the full parameter interval in `eq:approx`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Thermal

open Regular

/-- A classical gas family on a closed regular interval with the estimates
of `eq:background` and continuous dependence in every polynomial velocity norm. -/
structure RegularGas (ε S : ℝ) (G : ℝ → Gas) : Prop where
  /-- Joint smoothness, including the two endpoints in time. -/
  smooth : ∀ a ∈ parameters ε, ContDiffOn ℝ ∞ (fun p : ℝ × Phase => G a p.1 p.2.1 p.2.2)
    (Icc 0 S ×ˢ univ)
  /-- Unrestricted smoothness of every phase slice. -/
  phase : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (Function.uncurry (G a t))
  /-- The physical equation on every free line. -/
  flow : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ y v,
    HasDerivWithinAt (fun s => G a s (freeX ε s y v) v)
      ((ε ^ 2)⁻¹ * Q (G a t (freeX ε t y v)) (G a t (freeX ε t y v)) v) (Icc 0 S) t
  /-- Gaussian bounds with the lower exponent allowed to vary with the preparation. -/
  gaussian : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
    c * Real.exp (-C * bracket v ^ 2) ≤ G a t x v ∧ G a t x v ≤ C * sqrtM v
  /-- Strict positivity on the full slab. -/
  positive : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v, 0 < G a t x v
  /-- Uniform rapid velocity decay for all phase derivatives. -/
  velocity : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ z : Phase,
    bracket z.2 ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (G a t)) z‖ ≤ C
  /-- The departure from equilibrium has rapid decay in all phase variables. -/
  decay : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ z : Phase,
    (1 + ‖z‖) ^ k *
      ‖iteratedFDeriv ℝ n (fun w : Phase => G a t w.1 w.2 - M w.2) z‖ ≤ C
  /-- Spatial decay with the velocity weight needed for fast flights. -/
  spatial : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
    |G a t x v - M v| ≤ C * (bracket x)⁻¹ * bracket v ^ (-(8 : ℝ))
  /-- Uniform parameter continuity in every integer polynomial weight. -/
  dependence : ∀ k : ℕ, ∀ a ∈ parameters ε, ∀ δ : ℝ, 0 < δ → ∀ᶠ b in 𝓝[parameters ε] a,
    ∀ t ∈ Icc 0 S, ∀ x v, bracket v ^ k * |G b t x v - G a t x v| ≤ δ

end BoltzmannBlowup.Fluid.Thermal
