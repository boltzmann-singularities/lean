module

public import BoltzmannBlowup.Fluid.Conclusion.GainDerivative
public import BoltzmannBlowup.Fluid.Conventions
public import BoltzmannBlowup.Fluid.Current.Truncations
public import BoltzmannBlowup.Fluid.Eulerian.Main
public import BoltzmannBlowup.Fluid.GapEnergy.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Entropy
public import BoltzmannBlowup.Fluid.GaussianPulse.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Main
public import BoltzmannBlowup.Fluid.LerayEntropy.Coefficients
public import BoltzmannBlowup.Fluid.LerayEntropy.RefOperator
public import BoltzmannBlowup.Fluid.LerayEntropy.UnscaledFocus
public import BoltzmannBlowup.Fluid.LerayEntropy.ZeroCurrent
public import BoltzmannBlowup.Fluid.MainTheorem
public import BoltzmannBlowup.Fluid.MatrixNorm.Main
public import BoltzmannBlowup.Fluid.MaxwellEntropy.Flux
public import BoltzmannBlowup.Fluid.Mild.SharpFlight
public import BoltzmannBlowup.Fluid.PacketJets.Main
public import BoltzmannBlowup.Fluid.Regular.Construction
public import BoltzmannBlowup.Fluid.UniformMoment.Spacetime
public import BoltzmannBlowup.Fluid.UniformPerturb.Fast
public import BoltzmannBlowup.Fluid.Uniqueness.Main
public import BoltzmannBlowup.Fluid.VelocityTail.Main

/-!
# Fluid limit and prescription of singular currents

Theorem 1 (`th:main`) and Remarks 2–4 of the fluid manuscript.
`eq:profile` can be imposed separately from the classical fluid
evolution. Global solutions and their limiting velocities share
the initial data and the terminal time of the constructed families.

The comparison uses `GaussianPulse.exact_construction` for the plane
formula (3.1), series (3.4) and actual data (5.1). The global theorem
below provides the companion proof with compact phase cutoffs.
-/

@[expose] public section

noncomputable section

namespace BoltzmannBlowup.Fluid

/-- The same-trajectory theorem with an unrestricted classical pressure. -/
theorem global_classical {T : ℝ} {u : Field} (hT : 0 < T)
    (hu : ClassicalFlow 2 T u) (hw : Profile T u) : GlobalConclusion T u u :=
  global_theorem hT ((classicalFlow_iff_NS hT).mp hu) hw

end BoltzmannBlowup.Fluid
