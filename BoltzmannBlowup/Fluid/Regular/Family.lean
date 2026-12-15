module

public import BoltzmannBlowup.Fluid.Regular.PhysicalCollision
public import BoltzmannBlowup.Regularity.Lifting

/-!
# The family of differentiated physical fields

For the closed-interval smoothness assertion of `sec:regular`, generate a
linear family from all mixed phase derivatives by multiplying by velocity
coordinates and taking physical collision averages. Each member has
rapid velocity decay and the collision integrals have integrable majorants
uniform over the time slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open BoltzmannBlowup.Regular (Split outgoing incoming LinearFamily Representation)

namespace BoltzmannBlowup.Fluid.Regular

/-- Phase jets of a scalar field with a separate time variable. -/
def phaseJet (F : Material) (l : List Phase) : Material := fun t =>
  InitialChain.mixed (F t) l

/-- Regularity and uniform velocity decay of all phase jets. -/
structure PhysicalJets (S : ℝ) (F : Material) : Prop where
  /-- Each mixed derivative is continuous and rapidly decreasing in velocity. -/
  field : ∀ l, VelocityField S (phaseJet F l)
  /-- Appending a new outer derivative is allowed on the full slab. -/
  deriv : ∀ l h, ∀ t ∈ Icc 0 S, ∀ z,
    HasLineDerivAt ℝ (phaseJet F l t) (phaseJet F (h::l) t z) z h

/-- Physical fields built from phase derivatives by the operations
occurring when differentiating the equation. -/
inductive FlowFamily (F : Material) : Material → Prop
  /-- Every mixed phase derivative, including the undifferentiated field. -/
  | base (l : List Phase) : FlowFamily F (phaseJet F l)
  /-- The zero field. -/
  | zero : FlowFamily F (fun _ _ => 0)
  /-- A sum of fields. -/
  | add {U V : Material} (hu : FlowFamily F U) (hv : FlowFamily F V) :
      FlowFamily F (fun t z => U t z + V t z)
  /-- A scalar multiple. -/
  | scale (b : ℝ) {U : Material} (hu : FlowFamily F U) :
      FlowFamily F (fun t z => b * U t z)
  /-- A velocity component times the field. -/
  | component (c : Vel →L[ℝ] ℝ) {U : Material} (hu : FlowFamily F U) :
      FlowFamily F (fun t z => c z.2 * U t z)
  /-- An integral over a pair of velocities. -/
  | collide (P : Split) {U V : Material} (hu : FlowFamily F U) (hv : FlowFamily F V) :
      FlowFamily F (average P U V)

variable {F U V : Material} {S : ℝ}

/-- The generating field belongs to its family. -/
theorem family_self (F : Material) : FlowFamily F F := .base []

/-- Closure under sums over finite sets. -/
theorem FlowFamily.sum {ι : Type*} (s : Finset ι) (A : ι → Material)
    (h : ∀ i, FlowFamily F (A i)) : FlowFamily F (fun t z => ∑ i ∈ s, A i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (FlowFamily.zero (F := F))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- Closure under differences. -/
theorem FlowFamily.sub (hu : FlowFamily F U) (hv : FlowFamily F V) :
    FlowFamily F (fun t z => U t z - V t z) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hu.add (hv.scale (-1))

/-- The signed physical collision is in the generated family. -/
theorem FlowFamily.signed (hu : FlowFamily F U) : FlowFamily F (signed U) :=
  (hu.collide outgoing hu).sub (hu.collide incoming hu)

/-- Every expression in the family has uniform velocity decay. -/
theorem FlowFamily.velocity (hu : FlowFamily F U) (hj : PhysicalJets S F) :
    VelocityField S U := by
  induction hu with
  | base l => exact hj.field l
  | zero => exact .zero S
  | add _ _ ha hb => exact ha.add hb
  | scale b _ ha => exact ha.scale b
  | component c _ ha => exact ha.component c
  | collide P _ _ ha hb => exact ha.average hb P

/-- The differentiated physical fields form a linear family of
jointly continuous functions. -/
theorem PhysicalJets.linear (hj : PhysicalJets S F) : LinearFamily S (FlowFamily F) :=
  ⟨.zero,fun _ hu => (hu.velocity hj).cont,fun _ _ => FlowFamily.add,
    fun b _ => FlowFamily.scale b⟩

/-- The collision integrands of the family admit integral differentiation
along paths in space and time. -/
theorem PhysicalJets.represent (hj : PhysicalJets S F) (P : Split)
    (hu : FlowFamily F U) (hv : FlowFamily F V) :
    Representation S (FlowFamily F) (pairTerm P U V) := by
  have h₁ := hu.velocity hj
  have h₂ := hv.velocity hj
  obtain ⟨W,hi,hb⟩ := h₁.dominated h₂ P
  exact ⟨fun _ ht => h₁.integrable h₂ P ht,
    fun _ => ⟨W,hi,fun t ht z _ => hb t ht z⟩,_,hu.collide P hv,fun _ _ _ => rfl⟩

end BoltzmannBlowup.Fluid.Regular
