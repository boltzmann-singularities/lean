module

public import BoltzmannSoft.Plane.Collision.Operator
public import BoltzmannSoft.Plane.Mild.WeightedIteration
public import BoltzmannSoft.Plane.Conservation.Transport

/-!
# Conservative mild solutions of (1.1)

The characteristic definition in §1.2 for the dimension-two remark is
formulated on compact slabs. The line starts at the initial phase point
`z`. We require the velocity integrals to exist at almost every time
to exclude spurious values from non-integrable terms in (1.1),
`eq:be`. The time terms are integrated separately.

Main declarations `MildCharacteristic`, `ConservativeMildOn`, and `MassMildOn`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Plane

/-- Signed right-hand side of (1.1), with the gain and loss at the
same space-time point. -/
def collisionRhs (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  gain k f f t x v - f t x v * loss k f t x v

/-- The integrated form of (1.1) with datum (1.2) on the line with initial
position `z.1` and velocity `z.2`, including the integrability conditions
in the definition of a mild solution. -/
structure MildCharacteristic (k : Kernel) (d T : ℝ) (f : Gas) (z : Vel × Vel) : Prop where
  /-- At almost every time the two velocity integrals exist. -/
  velocity : ∀ᵐ s ∂volume.restrict (Icc 0 T),
    Integrable (gainTerm k (f s (z.1 + s • z.2)) (f s (z.1 + s • z.2)) z.2)
      collisionMeasure ∧
    Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f s (z.1 + s • z.2) w)
  /-- Time integrability of the gain. -/
  gain_time : IntegrableOn (fun s => gain k f f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- Time integrability of the loss term, including its density factor. -/
  loss_time : IntegrableOn (fun s => f s (z.1 + s • z.2) z.2 *
    loss k f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- The integrated equation holds up to each endpoint of the slab. -/
  equation : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 =
    datum k d z.1 z.2 + ∫ s in Icc 0 t, collisionRhs k f s (z.1 + s • z.2) z.2

/-- Nonnegative conservative mild solutions in the dimension-two remark on `[0,T]`.
The global continuation satisfies this for every finite endpoint. -/
structure ConservativeMildOn (k : Kernel) (d T : ℝ) (f : Gas) : Prop where
  /-- Joint measurability of the chosen representative. -/
  borel : BorelGas f
  /-- Nonnegativity on the slab. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  /-- Conservation of mass, momentum and energy. -/
  conserved : ∀ t ∈ Icc 0 T, Conserved k d f t
  /-- The mild equation on almost every free line. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildCharacteristic k d T f z

/-- Nonnegative mild solutions preserving mass. Nonnegativity only
needs to hold almost everywhere on each time slice. -/
structure MassMildOn (k : Kernel) (d T : ℝ) (f : Gas) : Prop where
  /-- Nonnegativity up to null sets at each time. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f t z.1 z.2
  /-- The mass integral is finite and agrees with the initial one. -/
  mass : ∀ t ∈ Icc 0 T, ConservesMoment k d f t (fun _ => 1)
  /-- The mild equation on almost every free line. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildCharacteristic k d T f z

/-- A Borel conservative solution is an admissible mass-preserving competitor. -/
theorem ConservativeMildOn.massMildOn {k : Kernel} {d T : ℝ} {f : Gas}
    (hf : ConservativeMildOn k d T f) : MassMildOn k d T f :=
  ⟨fun t ht => Filter.Eventually.of_forall (fun z => hf.nonneg t ht z.1 z.2),
    fun t ht => (hf.conserved t ht).1, hf.lines⟩

end BoltzmannSoft.Plane
