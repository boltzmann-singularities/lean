module

public import BoltzmannSoft.ChallengeStatement.Lebesgue

/-!
# Theorem 1 in the standalone statement

The definitions of `Challenge.lean` are imported through the bridge
module. The statement of `finite_time_focusing` is identical to the
standalone formulation of `theo:main` (1.1)–(1.4).
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoftChallenge

open Set MeasureTheory Filter Topology
open scoped FourierTransform ContDiff RealInnerProductSpace

/-- **Theorem 1.** For all cutoff soft potentials the explicit positive
amplitude threshold is uniform in the scattering law. The analytic
datum (1.2) gives a positive continuous conservative mild solution of
(1.1), unique among nonnegative mass-preserving mild solutions. It is
smooth and continuous in the critical phase Sobolev space on [0,1).
The singularities (1.3) and (1.4) hold for this same solution.
The range γ > −2 allows T = ∞. The nonzero angular
integral implies Lebesgue integrability on the cosine interval. -/
theorem finite_time_focusing (γ : ℝ) (hγ : -3 < γ) (hneg : γ < 0) (T : ℝ) (hT : 1 < T) :
    0 < amplitude γ T ∧
    (-2 < γ → ∀ U : ℝ, amplitude γ T = amplitude γ U) ∧
    ∀ b : ℝ → ℝ, (∀ᵐ μ ∂volume.restrict (Icc (-1 : ℝ) 1), 0 ≤ b μ) →
    (∫ μ in Icc (-1 : ℝ) 1, b μ) = 2 → ∀ d : ℝ, 0 < d → d ≤ amplitude γ T →
      (∀ x v, 0 < initialDatum γ d x v) ∧
      AnalyticOnNhd ℝ (fun z : R3 × R3 => initialDatum γ d z.1 z.2) univ ∧
      MemSobolev (sobolevOrder γ) (fun z => initialDatum γ d z.1 z.2) ∧
      ∃ f : Density, SolutionOn γ d T b f :=
  BoltzmannSoft.challenge_statement_ae γ hγ hneg T hT

end BoltzmannSoftChallenge
