module

public import Landau.Conventions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Initial and solution norms in Theorem 1

For the smooth functions of `theo:main`, we express H² on phase space
using square integrability of the classical derivatives through order two.
Fréchet derivatives carry operator norms. In finite dimension this choice
gives the same topology as summing over the coordinate derivatives.
`SmallDatum` records the linear bound in the amplitude,
`PhaseRegularity` requires continuity in that topology, and
`EntropyMomentBound` gives uniform control of the two integrals in §4.1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Landau

/-- The positive analytic datum (1.2) lies in H² ∩ Cᵦ², with each norm
component at most Cε. -/
def SmallDatum (ε C : ℝ) : Prop :=
  let F := fun z : Phase => datum ε z.1 z.2
  (∀ x v, 0 < datum ε x v) ∧ AnalyticOnNhd ℝ F univ ∧ ContDiff ℝ 2 F ∧
    ∀ j : ℕ, j ≤ 2 →
      (∀ z : Phase, ‖iteratedFDeriv ℝ j F z‖ ≤ C * ε) ∧
      Integrable (fun z => ‖iteratedFDeriv ℝ j F z‖ ^ 2) (volume.prod volume) ∧
      Real.sqrt (∫ z, ‖iteratedFDeriv ℝ j F z‖ ^ 2 ∂volume.prod volume) ≤ C * ε

/-- Each phase slice belongs to Cᵦ², and the family varies continuously
in H² before time one, including one-sided continuity at time zero. -/
def PhaseRegularity (f : Gas) : Prop :=
  let F := fun t (z : Phase) => f t z.1 z.2
  ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ 2 (F t) ∧
    ∀ j : ℕ, j ≤ 2 →
      (∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j (F t) z‖ ≤ C) ∧
      Integrable (fun z => ‖iteratedFDeriv ℝ j (F t) z‖ ^ 2) (volume.prod volume) ∧
      Tendsto (fun u => ∫ z, ‖iteratedFDeriv ℝ j (F u) z - iteratedFDeriv ℝ j (F t) z‖ ^ 2
        ∂volume.prod volume) (𝓝[Ico 0 1] t) (𝓝 0)

/-- The absolute entropy and second spatial moment are finite and
uniformly bounded up to the focus. -/
def EntropyMomentBound (f : Gas) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1,
    let E := fun z : Phase => f t z.1 z.2 * |Real.log (f t z.1 z.2)|
    let X := fun z : Phase => ‖z.1‖ ^ 2 * f t z.1 z.2
    Integrable E (volume.prod volume) ∧ Integrable X (volume.prod volume) ∧
      (∫ z, E z ∂volume.prod volume) ≤ C ∧ (∫ z, X z ∂volume.prod volume) ≤ C

/-- At time one there is a bounded C¹ trace, with uniform convergence
through the first derivative and convergence in the energy-weighted L¹ norm. -/
def Trace (f : Gas) (F : Phase → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧
    (∀ j : ℕ, j ≤ 1 →
      (∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ C) ∧
      TendstoUniformly (fun t z => iteratedFDeriv ℝ j (fun p : Phase => f t p.1 p.2) z)
        (iteratedFDeriv ℝ j F) (𝓝[<] 1)) ∧
    Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * F z) (volume.prod volume) ∧
    Tendsto (fun t => ∫ z : Phase, (1 + ‖z.2‖ ^ 2) * |f t z.1 z.2 - F z| ∂volume.prod volume)
      (𝓝[<] 1) (𝓝 0)

end Landau
