module

public import Landau.Conventions
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conservation of the collision invariants

Theorem 1 (`theo:main`), §4.1. Each moment of a phase slice is
absolutely convergent and equals its initial value for datum (1.2)
(`eq:data`). We use the same predicate before focusing and for the
time-one trace. Momentum is recorded coordinate by coordinate.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

/-- Absolute integrability of the moment of F with velocity test ψ and
equality of its integral to the corresponding moment of (1.2). -/
def Conserves (ε : ℝ) (F : Phase → ℝ) (ψ : Vel → ℝ) : Prop :=
  Integrable (fun z : Phase => ψ z.2 * F z) (volume.prod volume) ∧
    (∫ z : Phase, ψ z.2 * F z ∂volume.prod volume) =
      ∫ z : Phase, ψ z.2 * datum ε z.1 z.2 ∂volume.prod volume

/-- Conservation of mass, the three components of momentum, and energy. -/
def ConservationLaws (ε : ℝ) (F : Phase → ℝ) : Prop :=
  Conserves ε F (fun _ => 1) ∧
    (∀ i : Fin 3, Conserves ε F (fun v => v i)) ∧
    Conserves ε F (fun v => ‖v‖ ^ 2)

end Landau
