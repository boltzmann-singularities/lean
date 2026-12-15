module

public import BoltzmannBlowup.Collision.Operator
public import BoltzmannBlowup.Characteristics.LossLine
public import BoltzmannBlowup.Mild.WeightedIteration
public import BoltzmannBlowup.Conservation.Transport

/-!
# Conservative mild solutions of (1.1)

The characteristic definition in §1.2 of Theorem 1 (`theo:main`) is
formulated on compact slabs. The line starts at the initial phase point
`z`. We require the velocity integrals to exist at almost every time
so that the Bochner convention at non-integrable functions plays no
role. The time terms are integrated separately. No supremum estimate
or phase continuity is imposed on a competing solution in §2.4.

Main declarations `MildCharacteristic`, `ConservativeMildOn`, `ComparisonClass`
and `ComparisonData`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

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

/-- Nonnegative conservative mild solutions in Theorem 1 on `[0,T]`.
One may use all compact subintervals `[0,T]` with `T < 1` for the
half-open interval before the focus. -/
structure ConservativeMildOn (k : Kernel) (d T : ℝ) (f : Gas) : Prop where
  /-- Joint measurability of the chosen representative. -/
  borel : BorelGas f
  /-- Nonnegativity on the slab. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  /-- Conservation of mass, momentum and energy. -/
  conserved : ∀ t ∈ Icc 0 T, Conserved k d f t
  /-- The mild equation on almost every free line. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildCharacteristic k d T f z

/-- Line information sufficient for the positive-part estimate in §2.4.
Here integrability of the signed source alone is enough. -/
structure ComparisonBalance (k : Kernel) (data : Vel → Vel → ℝ) (T : ℝ) (f : Gas) (z : Vel × Vel) : Prop where
  /-- At almost every time the two velocity integrals exist. -/
  velocity : ∀ᵐ s ∂volume.restrict (Icc 0 T),
    Integrable (gainTerm k (f s (z.1 + s • z.2)) (f s (z.1 + s • z.2)) z.2)
      collisionMeasure ∧
    Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f s (z.1 + s • z.2) w)
  /-- Time integrability of the signed difference of gain and loss. -/
  source : IntegrableOn (fun s => collisionRhs k f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- The integrated equation holds up to each endpoint of the slab. -/
  equation : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 =
    data z.1 z.2 + ∫ s in Icc 0 t, collisionRhs k f s (z.1 + s • z.2) z.2

/-- The signed comparison equation with initial data (1.2). -/
abbrev ComparisonLine (k : Kernel) (d T : ℝ) (f : Gas) (z : Vel × Vel) : Prop :=
  ComparisonBalance k (datum k d) T f z

/-- The ordinary mild class gives the signed balance used in the comparison. -/
theorem MildCharacteristic.comparisonLine {k : Kernel} {d T : ℝ} {f : Gas} {z : Vel × Vel}
    (h : MildCharacteristic k d T f z) : ComparisonLine k d T f z :=
  ⟨h.velocity, h.gain_time.integrable.sub h.loss_time, h.equation⟩

/-- Comparison only uses the conservation law for the single
weight `1 + ‖v‖²`, a consequence of mass and energy conservation. -/
structure ComparisonClass (k : Kernel) (data : Vel → Vel → ℝ) (M T : ℝ) (f : Gas) : Prop where
  /-- Joint measurability. -/
  borel : BorelGas f
  /-- Nonnegativity on the slab. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  /-- Integrability of the combined weight. -/
  moment : ∀ t ∈ Icc 0 T, Integrable
    (fun z : Vel × Vel => bracket z.2 ^ 2 * f t z.1 z.2) (volume.prod volume)
  /-- Its integral equals the specified common value. -/
  conserved : ∀ t ∈ Icc 0 T,
    (∫ z : Vel × Vel, bracket z.2 ^ 2 * f t z.1 z.2 ∂volume.prod volume) = M
  /-- Almost every free line satisfies the integrated equation. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, ComparisonBalance k data T f z

/-- The comparison class for datum (1.2) with its conserved mass plus energy. -/
abbrev ComparisonData (k : Kernel) (d T : ℝ) (f : Gas) : Prop :=
  ComparisonClass k (datum k d)
    (∫ z : Vel × Vel, bracket z.2 ^ 2 * datum k d z.1 z.2 ∂volume.prod volume) T f

end BoltzmannBlowup
