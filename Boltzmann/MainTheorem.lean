module

public import Boltzmann.Construction.All
public import Boltzmann.Theorem.Original
public import Boltzmann.Theorem.Truncated
public import Boltzmann.Radial.Consequences
public import Boltzmann.Angular.Examples

/-!
# Theorem 1 and the results of §6

`focusingTheorem_holds` proves all three parts of `theo:main` for (N) and
(C). The existence statement is also available with the additional
properties recorded after the theorem and with uniqueness. The last
two results prove the Schwartz corollary and its diagonal consequence.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

variable {p γ s : ℝ} {N : Bool}

/-- The a priori estimate needed by the compactness argument, from §4. -/
theorem allOrders_holds (hp : Parameters p γ s N) (L : AngularLaw s N) :
    AllOrders p γ s L :=
  fun U _ => uniform_estimates hp L U

/-- Theorem 1 together with the uniqueness proposition of §6, including
validity through time one when k ≥ 1 and the local density bounds. -/
theorem focusingWithUniqueness_holds (hp : Parameters p γ s N) (L : AngularLaw s N) :
    FocusingWithUniqueness p γ s L :=
  (allOrders_holds hp L).focusingWithUniqueness hp

/-- Theorem 1 for a fixed choice of parameters and folded angular law. -/
theorem focusing_holds (hp : Parameters p γ s N) (L : AngularLaw s N) :
    Focusing p γ s L :=
  (focusingWithUniqueness_holds hp L).focusing

/-- Theorem 1 (`theo:main`, (1.1)–(1.4)) of *Finite-time blow-up of
time derivatives for the Boltzmann equation by kinetic focusing*. -/
theorem focusingTheorem_holds : FocusingTheorem :=
  fun _ _ _ _ hp L => focusing_holds hp L

/-- For every admissible choice of numerical parameters at least one
angular law exists and has the stated focusing and uniqueness properties. -/
theorem focusing_nonempty (hp : Parameters p γ s N) :
    ∃ L : AngularLaw s N, FocusingWithUniqueness p γ s L := by
  obtain ⟨L⟩ := AngularLaw.nonempty hp
  exact ⟨L, focusingWithUniqueness_holds hp L⟩

/-- The final corollary in §6, for all radii R ≥ 2 with an amplitude
threshold independent of the radius. -/
theorem schwartzApproximation_holds (hp : Parameters p γ s N) (L : AngularLaw s N) :
    SchwartzApproximation p γ s L :=
  (allOrders_holds hp L).schwartz hp

/-- The last paragraph of §6. The diagonal family tends to zero in
every fixed phase Sobolev norm while its derivative of order k + 1
at (1 − 1/R, 0, 0) tends to minus infinity. -/
theorem schwartzDiagonal_holds (hp : Parameters p γ s N) (L : AngularLaw s N) :
    SchwartzDiagonal p γ s L :=
  (schwartzApproximation_holds hp L).diagonal

end Boltzmann
