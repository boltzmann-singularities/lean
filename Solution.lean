module

public import BoltzmannBlowup.ChallengeStatement.Fluid.Main

/-!
# Prescribing a Navier–Stokes blow-up profile

The six results in `BoltzmannBlowup.Fluid.Registry` prove Theorem 1
(`th:main`) and Remarks 2–4 in the notation of `Challenge.lean`. They cover
the same-field theorem, independent smooth and weak profiles, the explicit
example, the conditional application and mild uniqueness.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowupChallenge

open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- Theorem 1 and Remarks 2–4. The prescribed current profile may agree with
the viscosity-two limiting flow or be chosen independently. The nonzero
example has no external premise. Only the viscosity-one application
uses the Alpöge–Buckmaster input. -/
theorem finite_time_singularities :
    (∀ T > (0:ℝ), ∀ u, Incompressible.ClassicalFlow 2 T u →
      Incompressible.Hypothesis T u (Incompressible.derivative u) →
        Incompressible.Prescription T u u) ∧
    (∀ T > (0:ℝ), ∀ u, Incompressible.ClassicalFlow 2 T u →
      ∀ w, Incompressible.Profile T w → Incompressible.Prescription T u w) ∧
    (∀ T > (0:ℝ), ∀ u, Incompressible.ClassicalFlow 2 T u →
      ∀ w dw, Incompressible.RoughProfile T w dw → Incompressible.WeakPrescription T u w dw) ∧
    (∀ T > (0:ℝ), ∃ Φ : R3 → R3, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      Incompressible.solenoidal Φ ∧ Φ ≠ 0 ∧
      Incompressible.Prescription T 0 (fun t => Incompressible.rescale
        (Incompressible.ell T t)⁻¹ Φ)) ∧
    (∀ u, Incompressible.AlpogeBuckmaster u →
      Incompressible.Prescription (1/2) (Incompressible.twice u) (Incompressible.twice u)) ∧
    (∀ ε > (0:ℝ), ∀ U ≥ (0:ℝ), ∀ F G, Incompressible.MildData ε U F →
      Incompressible.MildData ε U G → Incompressible.Same (F 0) (G 0) →
        ∀ t ∈ Icc 0 U, Incompressible.Same (F t) (G t)) := by
  exact ⟨fun _ hT _ hu hw => BoltzmannBlowup.Fluid.Registry.same_field hT hu hw,
    fun _ hT _ hu _ hw => BoltzmannBlowup.Fluid.Registry.independent hT hu hw,
    fun _ hT _ hu _ _ hw => BoltzmannBlowup.Fluid.Registry.weak hT hu hw,
    fun _ hT => BoltzmannBlowup.Fluid.Registry.example_zero hT,
    fun _ h => BoltzmannBlowup.Fluid.Registry.application h,
    fun _ _ _ _ _ _ hf hg => BoltzmannBlowup.Fluid.Registry.unique hf hg⟩

end BoltzmannBlowupChallenge
