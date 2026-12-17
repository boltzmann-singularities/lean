module

public import BoltzmannSoft.Regularity.Physical

/-!
# Time and phase derivatives in physical coordinates

Section 2.4 after `eq:product` (2.8). Repeated differentiation of
`eq:be` (1.1) in moving coordinates generates the fields in `Cascade`.
In physical coordinates there are additional coefficients from the
free shear. The family `PhysicalCascade` also allows multiplication by
linear forms in time, position and velocity. Theorem
`PhysicalCascade.derivative` gives closure under each joint directional
derivative, up to and including the initial boundary.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

/-- The free shear on time and phase space, in the direction from
physical coordinates to characteristic coordinates. -/
def tracePoint (p : ℝ × Phase) : ℝ × Phase := (p.1,backward p.1 p.2)

/-- Fields obtained by pulling moving collisions back to the original
coordinates and allowing polynomial coefficients in these coordinates. -/
inductive PhysicalCascade (F : Field) : (ℝ × Phase → ℝ) → Prop
  /-- A collision expression in the original variables. -/
  | pull {U : Field} (hu : Cascade F U) :
      PhysicalCascade F (fun p => U (tracePoint p).1 (tracePoint p).2)
  /-- Sum of two fields. -/
  | add {U V} (hu : PhysicalCascade F U) (hv : PhysicalCascade F V) :
      PhysicalCascade F (fun p => U p + V p)
  /-- Multiplication by a constant. -/
  | scale (b : ℝ) {U} (hu : PhysicalCascade F U) : PhysicalCascade F (fun p => b * U p)
  /-- Multiplication by a linear form. -/
  | linear (L : (ℝ × Phase) →L[ℝ] ℝ) {U} (hu : PhysicalCascade F U) :
      PhysicalCascade F (fun p => L p * U p)

variable {k : Kernel} {d T : ℝ} {f : Gas} {F : Field} {U : ℝ × Phase → ℝ}

/-- Pulling the moving solution back gives the physical solution. -/
theorem physicalCascade_self (f : Gas) :
    PhysicalCascade (moving f) (fun p => f p.1 p.2.1 p.2.2) := by
  simpa only [tracePoint,backward_apply,moving,sub_add_cancel] using
    PhysicalCascade.pull (cascade_self (moving f))

private theorem PhysicalCascade.sum {ι : Type*} (s : Finset ι) (G : ι → ℝ × Phase → ℝ)
    (h : ∀ i, PhysicalCascade F (G i)) : PhysicalCascade F (fun p => ∑ i ∈ s, G i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .pull .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem PhysicalCascade.apply_linear {D : ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ}
    (hd : ∀ v, PhysicalCascade F (fun p => D p v))
    (A : (ℝ × Phase) →L[ℝ] ℝ × Phase) :
    PhysicalCascade F (fun p => D p (A p)) := by
  let b := Module.finBasis ℝ (ℝ × Phase)
  let L := fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp A
  have he : (fun p => D p (A p)) = fun p => ∑ i, L i p * D p (b i) := by
    funext p
    have h : ∑ i, L i p • b i = A p := b.sum_repr (A p)
    rw [← h,map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [he]
  exact PhysicalCascade.sum _ _ fun i => .linear _ (hd _)

private theorem trace_derivative :
    ∃ J : ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ × Phase,
      (∀ p, HasFDerivAt tracePoint (J p) p) ∧
      ∀ v, ∃ A : (ℝ × Phase) →L[ℝ] ℝ × Phase, ∀ p, J p v = v + A p := by
  let a := ContinuousLinearMap.fst ℝ ℝ Phase
  let b := ContinuousLinearMap.snd ℝ ℝ Phase
  let c := (ContinuousLinearMap.snd ℝ Vel Vel).comp b
  let L : (ℝ × Phase) →L[ℝ] ℝ × Phase :=
    (0 : (ℝ × Phase) →L[ℝ] ℝ).prod ((-c).prod 0)
  have he : tracePoint = fun p => p + a p • L p := by
    funext p
    ext <;> simp [tracePoint,backward_apply,a,b,c,L,sub_eq_add_neg]
  refine ⟨fun p => ContinuousLinearMap.id ℝ _ + (a p • L + a.smulRight (L p)), ?_, ?_⟩
  · intro p
    rw [he]
    exact (hasFDerivAt_id p).add (a.hasFDerivAt.smul L.hasFDerivAt)
  · intro v
    exact ⟨a.smulRight (L v) + a v • L, fun _ => rfl⟩

/-- The derivative on the closed slab has all its directional evaluations
in the same family of weighted physical fields. -/
theorem PhysicalCascade.derivative (hu : PhysicalCascade (moving f) U)
    (hf : PreFocus k d f) (h₀ : 0 < T) (hT : T < 1) :
    ∃ D : ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ,
      (∀ v, PhysicalCascade (moving f) (fun p => D p v)) ∧
      ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase), HasFDerivWithinAt U (D p) (Icc 0 T ×ˢ univ) p := by
  induction hu with
  | @pull V hv =>
    have hj := moving_jets hf hT
    obtain ⟨D,hD,hd⟩ := (hj.linear hT).slab_rule h₀ hv
      (hv.time hf hj h₀ hT) (hv.phase_interior hj hT)
    obtain ⟨J,hJ,he⟩ := trace_derivative
    have hc (v : ℝ × Phase) : PhysicalCascade (moving f) (fun p => D (tracePoint p) v) :=
      .pull (hD v)
    have hm : MapsTo tracePoint (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
      fun p hp => ⟨hp.1,mem_univ _⟩
    refine ⟨fun p => (D (tracePoint p)).comp (J p), fun v => ?_, fun p hp =>
      (hd _ (hm hp)).comp p (hJ p).hasFDerivWithinAt hm⟩
    obtain ⟨A,ha⟩ := he v
    simp only [ContinuousLinearMap.comp_apply,ha,map_add]
    exact (hc v).add (PhysicalCascade.apply_linear hc A)
  | add _ _ ih iu =>
    obtain ⟨D,hD,hd⟩ := ih
    obtain ⟨E,hE,he⟩ := iu
    exact ⟨fun p => D p + E p,fun v => (hD v).add (hE v), fun p hp => (hd p hp).add (he p hp)⟩
  | scale b _ ih =>
    obtain ⟨D,hD,hd⟩ := ih
    exact ⟨fun p => b • D p,fun v => .scale b (hD v),fun p hp => (hd p hp).const_mul b⟩
  | @linear L V hv ih =>
    obtain ⟨D,hD,hd⟩ := ih
    refine ⟨fun p => L p • D p + V p • L,fun v => ?_,fun p hp =>
      L.hasFDerivAt.hasFDerivWithinAt.mul (hd p hp)⟩
    simp only [add_apply,smul_apply,smul_eq_mul,
      mul_comm (V _) (L v)]
    exact (PhysicalCascade.linear L (hD v)).add (.scale (L v) hv)

end BoltzmannSoft.Regular
