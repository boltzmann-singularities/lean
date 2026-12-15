module

public import BoltzmannBlowup.Fluid.Hydro.Scale

/-!
# The zero fluid trajectory

The unconditional application in Remark 2 uses zero velocity in
`eq:NS`. The pressure can be chosen equal to zero as well. This gives
the strong regularity and the compact initial support for any viscosity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Example

open Regular

private theorem xDeriv_zero (l : List (Fin 3)) : xDeriv l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [xDeriv,ih,fderiv_zero]
    rfl

private theorem regular_zero (S : ℝ) : HydroRegular S 0 := by
  refine ⟨fun _ _ => contDiff_const,fun l => ?_,fun l => ?_⟩
  · simp only [Pi.zero_apply,xDeriv_zero]
    exact continuousOn_const
  · refine ⟨0,le_rfl,fun _ _ => ?_⟩
    simp [xDeriv_zero]

private theorem time_zero (S : ℝ) : hydroTime S 0 = 0 := by
  funext t x
  exact congrFun (derivWithin_const (Icc 0 S) (0:ℝ)) t

private theorem component_zero (S : ℝ) : HydroComponent S 0 := by
  refine ⟨regular_zero S,?_,fun l t _ x => ?_⟩
  · rw [time_zero]
    exact regular_zero S
  · simp only [time_zero,Pi.zero_apply,xDeriv_zero]
    exact hasDerivWithinAt_const _ _ _

/-- Zero velocity and pressure solve the strong equations at any viscosity. -/
theorem navierStokes_zero (ν S : ℝ) : NavierStokes ν S 0 0 := by
  have he (i : Fin 3) : component 0 i = 0 := rfl
  refine ⟨fun _ => component_zero S, component_zero S, HasCompactSupport.zero,?_,?_⟩
  · intro t _ x
    simp [he,xDeriv_zero]
  · intro t _ x i
    simp [he,xDeriv_zero,time_zero]

/-- The zero solution meets the viscosity-two hypothesis on every interval. -/
theorem ns_zero (T : ℝ) : NS T 0 := ⟨0,fun S _ => navierStokes_zero 2 S⟩

end BoltzmannBlowup.Fluid.Example
