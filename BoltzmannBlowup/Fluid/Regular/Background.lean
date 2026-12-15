module

public import BoltzmannBlowup.Fluid.Regular.Basic
public import BoltzmannBlowup.Fluid.Entropy
public import BoltzmannBlowup.Fluid.Thermal.Tail

/-!
# Regular solutions with a density parameter

This is the output of §2, `sec:regular`, for the perturbation and diagonal
steps of §5–6. The constants in the regularity assertions are uniform in
the full preparation interval for a fixed Knudsen number. Rapid phase
decay of the fluctuation implies in particular `eq:background`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Regular

/-- Preparation interval for the density parameter. -/
def parameters (ε : ℝ) : Set ℝ := Icc (-Real.sqrt ε) (Real.sqrt ε)

/-- A regular family, with uniform bounds on the closed time interval. -/
structure RegularFamily (ε T : ℝ) (G : ℝ → Gas) : Prop where
  /-- Smoothness up to both ends of the interval. -/
  smooth : ∀ a ∈ parameters ε, ContDiffOn ℝ ∞ (fun p : ℝ × Phase => G a p.1 p.2.1 p.2.2)
    (Icc 0 T ×ˢ univ)
  /-- Unrestricted phase smoothness at every time. -/
  phase : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (Function.uncurry (G a t))
  /-- Boltzmann equation in the incompressible scaling. -/
  flow : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ∀ y v,
    HasDerivWithinAt (fun s => G a s (freeX ε s y v) v)
      ((ε ^ 2)⁻¹ * Q (G a t (freeX ε t y v)) (G a t (freeX ε t y v)) v) (Icc 0 T) t
  /-- Gaussian bounds, allowing a temperature below one. -/
  gaussian : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ∀ x v,
    c * thermalTail c v ≤ G a t x v ∧ G a t x v ≤ C * sqrtM v
  /-- Strict positivity. -/
  positive : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ∀ x v, 0 < G a t x v
  /-- All phase derivatives are rapidly decreasing in velocity. -/
  velocity : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ∀ z : Phase,
    bracket z.2 ^ k * ‖iteratedFDeriv ℝ n (Function.uncurry (G a t)) z‖ ≤ C
  /-- The nonconstant part has additional spatial decay. -/
  decay : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ∀ z : Phase,
    (1 + ‖z‖) ^ k *
      ‖iteratedFDeriv ℝ n (fun w : Phase => G a t w.1 w.2 - M w.2) z‖ ≤ C
  /-- Spatial estimate used along the fast flights in `eq:background`. -/
  spatial : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T, ∀ x v,
    |G a t x v - M v| ≤ C * (bracket x)⁻¹ * bracket v ^ (-(8 : ℝ))
  /-- Dependence on the preparation parameter in a weighted supremum norm. -/
  dependence : ∀ a ∈ parameters ε, ∀ δ : ℝ, 0 < δ → ∀ᶠ b in 𝓝[parameters ε] a,
    ∀ t ∈ Icc 0 T, ∀ x v, bracket v ^ (8 : ℕ) * |G b t x v - G a t x v| ≤ δ

/-- Weighted first-order preparation error in part (i) of the theorem. -/
def initialError (ε : ℝ) (U : Field) (F : Gas) (x v : Vel) : ℝ :=
  ε⁻¹ * (F 0 x v - M v) - M v * ⟪v, U 0 x⟫

/-- Approximation on an interval extending through the designated focus time. -/
structure Background (ε T T' δ : ℝ) (U : Field) (G : ℝ → Gas) : Prop
    extends RegularFamily ε T' G where
  /-- The initial perturbation of the Maxwellian vanishes outside a fixed ball. -/
  support : ∃ R : ℝ, 0 < R ∧ ∀ a ∈ parameters ε, ∀ x v, R ≤ ‖x‖ → G a 0 x v = M v
  /-- Preparation of the entropy. -/
  entropy_bound : ∀ a ∈ parameters ε,
    Integrable (fun z : Phase => entropyTerm z.2 (G a 0 z.1 z.2)) (volume.prod volume) ∧
    |(ε ^ 2)⁻¹ * entropy (G a 0) - (∫ x, ‖U 0 x‖ ^ 2) / 2| ≤ δ
  /-- Preparation in weighted phase L¹. -/
  initial : ∀ a ∈ parameters ε,
    Integrable (phaseWeight 2 (initialError ε U (G a))) (volume.prod volume) ∧
    phaseNorm 2 (initialError ε U (G a)) ≤ δ
  /-- Density and full rescaled current on the regular interval. -/
  approx : ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 T', ∀ x,
    |rho (G a) t x - 1| ≤ δ ∧ ‖current ε (G a) t x - U t x‖ ≤ δ
  /-- Density is strictly above one at the negative endpoint. -/
  above : 1 < rho (G (-Real.sqrt ε)) T 0
  /-- Density is strictly below one at the positive endpoint. -/
  below : rho (G (Real.sqrt ε)) T 0 < 1

end BoltzmannBlowup.Fluid.Regular
