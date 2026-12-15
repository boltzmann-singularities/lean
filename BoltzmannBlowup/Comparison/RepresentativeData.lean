module

public import BoltzmannBlowup.Comparison.Data

/-!
# The class of conservative mild competitors up to null sets

For the uniqueness part of Theorem 1 (`theo:main`, §2.4) we can take
competitors without any joint measurability assumption. The conservation
laws give measurable slices up to null sets, and the integrated equation
gives continuous traces on almost every free line. Both velocity integrals
exist almost everywhere by collision exchange and the moment bounds.
The stronger requirements in `ConservativeMildOn` are convenient for the
constructed representative.

Main declaration `ConservativeMildOn.toAE`.
-/

@[expose] public section

open Set MeasureTheory

namespace BoltzmannBlowup

/-- The integrated equation on one free characteristic. The two terms
in (1.1) are locally integrable separately. Absolute convergence in
the collision variables will follow from the conservation laws. -/
structure MildLineAE (k : Kernel) (d T : ℝ) (f : Gas) (z : Vel × Vel) : Prop where
  /-- Time integrability of the gain. -/
  gain_time : IntegrableOn (fun s => gain k f f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- Time integrability of the product of density and frequency. -/
  loss_time : IntegrableOn (fun s => f s (z.1 + s • z.2) z.2 *
    loss k f s (z.1 + s • z.2) z.2) (Icc 0 T)
  /-- The integrated equation holds on the whole slab. -/
  equation : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 =
    datum k d z.1 z.2 + ∫ s in Icc 0 t, collisionRhs k f s (z.1 + s • z.2) z.2

/-- A competitor in the uniqueness clause of Theorem 1 on a closed slab.
Nonnegativity is only required almost everywhere in phase at each time. -/
structure ConservativeMildAEOn (k : Kernel) (d T : ℝ) (f : Gas) : Prop where
  /-- Nonnegativity on each phase slice up to a null set. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f t z.1 z.2
  /-- Preservation of mass, momentum and energy. -/
  conserved : ∀ t ∈ Icc 0 T, Conserved k d f t
  /-- The integrated equation almost everywhere in initial phase space. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, MildLineAE k d T f z

/-- Arbitrary nonnegative conservative mild solutions up to time one,
with separate integrability on every compact slab starting at zero. -/
def ConservativeMildAEBefore (k : Kernel) (d : ℝ) (f : Gas) : Prop :=
  ∀ T ∈ Ico (0 : ℝ) 1, ConservativeMildAEOn k d T f

/-- Every solution in the class of chosen representatives is also
admissible in the larger class of competitors. -/
theorem ConservativeMildOn.toAE {k : Kernel} {d T : ℝ} {f : Gas}
    (hf : ConservativeMildOn k d T f) : ConservativeMildAEOn k d T f := by
  refine ⟨fun t ht => Filter.Eventually.of_forall (fun z => hf.nonneg t ht z.1 z.2),
    hf.conserved, ?_⟩
  filter_upwards [hf.lines] with z hz
  exact ⟨hz.gain_time, hz.loss_time, hz.equation⟩

end BoltzmannBlowup
