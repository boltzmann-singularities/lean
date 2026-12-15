module

public import BoltzmannBlowup.Collision.Geometry
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Free transport preserves phase volume

For any real displacement parameter the characteristic shear is a
measurable equivalence preserving the product of Lebesgue measures.
This applies in particular to free flight at scaled velocity in `eq:BE`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup

/-- Phase space translation by free transport, as a measurable equivalence. -/
def flightShear (t : ℝ) : Vel × Vel ≃ᵐ Vel × Vel where
  toFun z := (z.1 + t • z.2, z.2)
  invFun z := (z.1 - t • z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by change Measurable (fun z : Vel × Vel => (z.1 + t • z.2, z.2)); fun_prop
  measurable_invFun := by change Measurable (fun z : Vel × Vel => (z.1 - t • z.2, z.2)); fun_prop

/-- Free transport preserves phase volume for every real time. -/
theorem measurePreserving_flight_shear (t : ℝ) :
    MeasurePreserving (fun z : Vel × Vel => (z.1 + t • z.2, z.2))
      (volume.prod volume) (volume.prod volume) := by
  have hi : MeasurePreserving (@id Vel) volume volume := ⟨measurable_id, Measure.map_id⟩
  have hs : MeasurePreserving (@Prod.swap Vel Vel) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have h := hi.skew_product (μc := (volume : Measure Vel)) (μd := volume)
    (g := fun v x => x + t • v) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ (fun v => map_add_right_eq_self volume (t • v)))
  exact hs.comp (h.comp hs)

/-- An integral over the initial position of a characteristic can be taken
over its final position instead. This is valid even before integrability
has been proved. -/
theorem integral_flight_shear (t : ℝ) (F : Vel × Vel → ℝ) :
    (∫ z : Vel × Vel, F (z.1 + t • z.2, z.2) ∂volume.prod volume) =
    ∫ z, F z ∂volume.prod volume :=
  (measurePreserving_flight_shear t).integral_comp (flightShear t).measurableEmbedding F

end BoltzmannBlowup
