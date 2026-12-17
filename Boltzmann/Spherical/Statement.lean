module

public import Boltzmann.Spherical.Kernel

/-!
# Theorem 1 and §6 on the full sphere

In `eq:boltz` (1.1) take the unfolded differential cross section b,
a function of the cosine of the scattering angle. This version of
`theo:main` uses the signed product integral or its symmetric truncations
both for the constructed density and in the class of competitors.
The initial data, estimates and function spaces are precisely those in
the standalone problem. Only the angular description changes.

See `Focusing` and `SchwartzApproximation`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open Set Filter Topology
open scoped ContDiff

/-- A distributional solution with the full-sphere collision value at all times in S. -/
def Solution (γ : ℝ) (N : Bool) (b : ℝ → ℝ) (g : Vel → Vel → ℝ) (f : Gas)
    (S : Set ℝ) : Prop :=
  (∀ x v, f 0 x v = g x v) ∧
  (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v) ∧
  ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) ∧
  ∃ q : Gas, BoltzmannChallenge.Distributional f q ∧ ∀ t ∈ S, ∀ x v,
    Value γ N b (f t x) v (q t x v) ∧
    HasDerivWithinAt (fun u => f u (x + (u - t) • v) v) (q t x v) (Icc 0 2) t

/-- Proposition 4 with the signed product integral for the competitor.
The constant in its weighted bound may be arbitrarily large. -/
def UniqueSolution (p γ : ℝ) (N : Bool) (b : ℝ → ℝ) (g : Vel → Vel → ℝ) (f : Gas) : Prop :=
  ∀ T ∈ Icc (0 : ℝ) 2, ∀ h : Gas,
    (∀ x v, h 0 x v = g x v) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ h t x v) →
    ContinuousOn (fun z : ℝ × Vel × Vel => h z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x v, ∃ q : ℝ,
      Value γ N b (h t x) v q ∧
      HasDerivAt (fun u => h u (x + (u - t) • v) v) q t) →
    (N = true → ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x, ContDiff ℝ 2 (h t x)) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v ≤ B * BoltzmannChallenge.W p t x v) →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v = f t x v

/-- Theorem 1 together with the uniqueness proposition of §6.
The same source satisfies the weak equation and the classical collision law. -/
def Focusing (p γ s : ℝ) (N : Bool) (b : ℝ → ℝ) : Prop :=
  ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
    (∀ j, 0 < A j) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    (∀ x v, 0 < BoltzmannChallenge.datum p ε x v) ∧
    AnalyticOnNhd ℝ (fun z : Vel × Vel => BoltzmannChallenge.datum p ε z.1 z.2) univ ∧
    ∃ f : Gas,
      Solution γ N b (BoltzmannChallenge.datum p ε) f
        {t ∈ Icc (0 : ℝ) 2 | t ≠ 1 ∨ 1 ≤ BoltzmannChallenge.k p γ s} ∧
      (∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v, 0 < f t x v) ∧
      BoltzmannChallenge.SmoothOffFocus f ∧
      BoltzmannChallenge.MomentBounds f ∧
      BoltzmannChallenge.PhaseRegular (BoltzmannChallenge.k p γ s) f ∧
      BoltzmannChallenge.Approximation p ε (BoltzmannChallenge.k p γ s) A f
        (BoltzmannChallenge.free p ε) ∧
      (∀ a : ℝ, 0 ≤ a → BoltzmannChallenge.ContinuousSobolev a f) ∧
      BoltzmannChallenge.Blowup (BoltzmannChallenge.alpha p γ s) (BoltzmannChallenge.nu N s)
        (BoltzmannChallenge.k p γ s) ε δ c C f ∧
      UniqueSolution p γ N b (BoltzmannChallenge.datum p ε) f

/-- The Schwartz family in Corollary 5 for the same full-sphere equation.
Every truncation radius and amplitude share the comparison constants. -/
def SchwartzApproximation (p γ s : ℝ) (N : Bool) (b : ℝ → ℝ) : Prop :=
  ∃ ε₀ c C : ℝ, ∃ F : ℝ → ℝ → Gas, 0 < ε₀ ∧ 0 < c ∧ 0 < C ∧
    (∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      Solution γ N b (BoltzmannChallenge.truncated p ε R 0) (F R ε) (Icc 0 2) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => F R ε z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) ∧
      BoltzmannChallenge.Rapid (F R ε)) ∧
    (∀ a : ℝ, 0 ≤ a → ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 2 ≤ R → ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      BoltzmannChallenge.ContinuousSobolev a (F R ε) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, BoltzmannChallenge.phaseNorm a (fun z => F R ε t z.1 z.2) ≤ B * ε) ∧
    (∀ᶠ R : ℝ in atTop, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      c * ε ^ 2 *
        BoltzmannChallenge.rate (BoltzmannChallenge.alpha p γ s)
          (BoltzmannChallenge.nu N s) (1 / R) ≤
        -BoltzmannChallenge.timeD (BoltzmannChallenge.k p γ s + 1) (F R ε) (1 - 1 / R) 0 0 ∧
        -BoltzmannChallenge.timeD (BoltzmannChallenge.k p γ s + 1) (F R ε) (1 - 1 / R) 0 0 ≤
          C * ε ^ 2 * BoltzmannChallenge.rate (BoltzmannChallenge.alpha p γ s)
            (BoltzmannChallenge.nu N s) (1 / R))

end Boltzmann.Spherical
