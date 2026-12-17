module

public import BoltzmannSoft.Plane.Collision.Geometry
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Transport and the conserved quantities of the dimension-two remark

For (1.1), `eq:be`, §2.2 changes variables between the initial point of a free
characteristic and its position at time `t`. The shear preserves the
product Lebesgue measure. The definitions specify mass,
momentum and energy for the planar solution.

§2.2, the dimension-two remark. Main declarations `measurePreserving_flight_shear`,
`ConservesMoment` and `Conserved`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannSoft.Plane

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

/-- The analogous identity for nonnegative extended integrals. -/
theorem lintegral_flight_shear (t : ℝ) (F : Vel × Vel → ENNReal) :
    (∫⁻ z : Vel × Vel, F (z.1 + t • z.2, z.2) ∂volume.prod volume) =
    ∫⁻ z, F z ∂volume.prod volume :=
  (measurePreserving_flight_shear t).lintegral_comp_emb (flightShear t).measurableEmbedding F

/-- The moment with test function `W` exists absolutely and equals its
initial value. The initial datum is fixed by (1.2), `eq:datum`. -/
def ConservesMoment (k : Kernel) (d : ℝ) (f : Gas) (t : ℝ) (W : Vel → ℝ) : Prop :=
  Integrable (fun z : Vel × Vel => W z.2 * f t z.1 z.2) (volume.prod volume) ∧
    (∫ z : Vel × Vel, W z.2 * f t z.1 z.2 ∂volume.prod volume) =
    ∫ z : Vel × Vel, W z.2 * datum k d z.1 z.2 ∂volume.prod volume

/-- Conservation in the dimension-two remark, with momentum stated in
each of the two Euclidean coordinates. -/
def Conserved (k : Kernel) (d : ℝ) (f : Gas) (t : ℝ) : Prop :=
  ConservesMoment k d f t (fun _ => 1) ∧
  (∀ i : Fin 2, ConservesMoment k d f t (fun v => v i)) ∧
  ConservesMoment k d f t (fun v => ‖v‖ ^ 2)

end BoltzmannSoft.Plane
