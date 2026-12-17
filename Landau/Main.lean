module

public import Landau.Construction.Classical
public import Landau.Conservation.Statement
public import Landau.Data.Statements
public import Landau.Singularity.Statement

/-!
# Kinetic focusing, Theorem 1

The statement of `theo:main` in physical variables. The constant C
bounds the initial norms, the profile error and the error in the
coefficient c. The threshold and C are chosen before ε. The solution,
the time-one trace and the coefficient are then shared by every clause.
No bounds for an auxiliary moving solution appear among the hypotheses.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau

/-- The conclusions of Theorem 1 for one amplitude and a single physical
solution f, trace F and singular coefficient c. -/
structure FocusingSolution (ε C : ℝ) (f : Gas) (F : Phase → ℝ) (c : ℝ) : Prop where
  /-- Initial value (1.2). -/
  initial : ∀ x v, f 0 x v = datum ε x v
  /-- Strict positivity throughout the pre-focusing interval. -/
  positive : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 < f t x v
  /-- A uniform phase-space bound through focusing. -/
  bounded : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, f t x v ≤ C * ε
  /-- Joint smoothness, with derivatives at 0 taken from the right. -/
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) (Ico 0 1 ×ˢ univ)
  /-- The collision matrix exists absolutely and (1.1) holds on each characteristic. -/
  equation : LandauEquation f
  /-- Pointwise equation (1.1) in terms of the two separate derivatives. -/
  pointwise : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, transportDerivative f t x v = collision (f t x) v
  /-- H² continuity and bounded continuous derivatives through order two on each slice. -/
  regularity : PhaseRegularity f
  /-- Relative profile error (1.3). -/
  profile : ProfileBound ε C f
  /-- Comparison with every admissible solution, including nonnegative ones. -/
  unique : UniqueBeforeFocus ε f
  /-- Mass, momentum and energy are finite and constant. -/
  conservation : ∀ t ∈ Ico (0 : ℝ) 1, ConservationLaws ε (fun z => f t z.1 z.2)
  /-- Uniform control of the absolute entropy and second spatial moment. -/
  moments : EntropyMomentBound f
  /-- Convergence in bounded C¹ and energy-weighted L¹ to the trace. -/
  trace : Trace f F
  /-- Positivity persists at the focusing trace. -/
  trace_positive : ∀ z, 0 < F z
  /-- Conservation through the terminal trace, as in §4.1. -/
  trace_conservation : ConservationLaws ε F
  /-- The three scale limits in (1.4), with strict signs. -/
  hydrodynamics : HydroLimit ε f
  /-- Sign of the common curvature parameter. -/
  coefficient_pos : 0 < c
  /-- The O(ε) estimate for c, uniform over the allowed amplitudes. -/
  coefficient : |c + deriv B 1| ≤ C * ε
  /-- Equations (1.5) and (1.6) for the same f, F and c. -/
  singularity : FocusingLaws ε c f F

/-- Theorem 1 (`theo:main`). Arbitrarily small positive analytic data
give bounded classical solutions with the stated focusing singularity. -/
def KineticFocusing : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
    SmallDatum ε C ∧ ∃ f F c, FocusingSolution ε C f F c

end Landau
