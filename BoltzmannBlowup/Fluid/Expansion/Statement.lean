module

public import BoltzmannBlowup.Fluid.Energy.Basic
public import BoltzmannBlowup.Fluid.Hydro
public import BoltzmannBlowup.Fluid.Expansion.Preparation

/-!
# Error bounds required for the regular gas

Global statement of the coefficient construction in §2 (`sec:regular`,
`eq:approx`). The error proportional to the thermal amplitude can be
made arbitrarily small after fixing the bound on the comparison profile.
This order allows the thermal sign to survive the energy estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open Energy Regular

/-- Approximate fluctuations for a regular viscosity-two trajectory. -/
def ApproximationStatement : Prop :=
  ∀ {T : ℝ} {U : Field} {p : ℝ → Vel → ℝ}, 0 < T → HydroSolution T U p →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (V : ℝ) (ψ : Vel → ℝ), 0 ≤ V ∧ ψ 0 = 1 ∧ (∀ x, |ψ x| ≤ 1) ∧
        ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Prepared ε (datum ε (U 0) ψ) ∧
          ∀ a ∈ Icc (-Real.sqrt ε) (Real.sqrt ε), ∃ A : Gas,
            Approximation ε T B V (V * ε ^ 2 + δ * a ^ 2) A ∧
            InitialError (V * ε ^ 2) (datum ε (U 0) ψ a) (A 0) ∧
            ∀ t ∈ Icc 0 T, ∀ x,
              Integrable (fun v => (A t x v - sqrtM v * lead (U t x) (a * ψ x) v) ^ 2) ∧
              (∫ v, (A t x v - sqrtM v * lead (U t x) (a * ψ x) v) ^ 2) ≤ V * ε ^ 2

end BoltzmannBlowup.Fluid.Expansion
