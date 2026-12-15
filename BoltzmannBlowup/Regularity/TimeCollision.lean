module

public import BoltzmannBlowup.Regularity.Cascade
public import BoltzmannBlowup.Regularity.TimeShift

/-!
# Time differentiation of a nested collision

In §2.5 after `eq:product` (2.7), differentiating the shifted inputs in
time introduces powers of the relative speed. Here the chain rule gives
directions depending on the collision variables. Expanding those in a
fixed basis absorbs their coefficients into the polynomially growing
multipliers. Consequently, the derivative is still represented by the
same family of weighted collision integrals.
The main closure result is `TimeMember.collide`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Regular

/-- Existence of a representative in the family for an interior time derivative. -/
def TimeMember (T : ℝ) (F U : Field) : Prop :=
  ∃ U', Cascade F U' ∧ ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => U s z) (U' t z) t

variable {T : ℝ} {F U V : Field} {a : CollisionSpace → ℝ}

/-- A joint derivative field with values in the dual of space-time. -/
private abbrev Joint := ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ

private theorem joint_derivative (hj : PhaseJets T F) (h₀ : 0 < T) (hT : T < 1)
    (hu : Cascade F U) (ht : TimeMember T F U) :
    ∃ D : Joint, (∀ v, Cascade F (fun t z => D (t,z) v)) ∧
      ∀ t ∈ Ioo 0 T, ∀ z : Phase,
        HasFDerivAt (fun q : ℝ × Phase => U q.1 q.2) (D (t,z)) (t,z) := by
  obtain ⟨D,hD,hd⟩ := (hj.linear hT).slab_rule h₀ hu ht (hu.phase_interior hj hT)
  exact ⟨D,hD,fun t ht z => (hd (t,z) ⟨Ioo_subset_Icc_self ht,mem_univ _⟩).hasFDerivAt
    (slab_mem_nhds ht z)⟩

/-- Time derivative along a displaced input. -/
private def shifted (D : Joint) (b : CollisionSpace → Vel) : Integrand :=
  fun t z p => D (t,shift t z (b p)) (1, -(b p), 0)

private theorem shifted_sum (D : Joint) (b : CollisionSpace → Vel)
    (hb : Continuous b) (hB : ∀ p, ‖b p‖ ≤ ‖p.1‖) :
    ∃ n : ℕ, ∃ c : Fin n → CollisionSpace → ℝ, (∀ i, Poly (c i)) ∧
      ∃ v : Fin n → ℝ × Phase, ∀ t z p, shifted D b t z p =
        ∑ i, c i p * D (t,shift t z (b p)) (v i) := by
  obtain ⟨n,c,hc,v,hv⟩ := time_coefficients b hb hB
  refine ⟨n,c,hc,v,fun t z p => ?_⟩
  simp only [shifted,hv p,map_sum,map_smul,smul_eq_mul]

private theorem represent_left (hj : PhaseJets T F) (hT : T < 1) (S : Split) (ha : Poly a)
    {D : Joint} (hD : ∀ v, Cascade F (fun t z => D (t,z) v)) (hv : Cascade F V) :
    Representation T (Cascade F) (fun t z p =>
      a p * (shifted D S.left t z p * V t (shift t z (S.right p)))) := by
  obtain ⟨n,c,hc,v,h⟩ := shifted_sum D S.left S.left_cont (fun p => (S.displacements p).1)
  let A : Fin n → Integrand := fun i t z p =>
    a p * c i p * pair S (fun u y => D (u,y) (v i)) V t z p
  have ha' (i : Fin n) : Representation T (Cascade F) (A i) :=
    hj.represent hT S (ha.mul (hc i)) (hD (v i)) hv
  have he (t : ℝ) (z : Phase) (p : CollisionSpace) :
      a p * (shifted D S.left t z p * V t (shift t z (S.right p))) = ∑ i, A i t z p := by
    rw [h,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A pair
    ring
  simp only [he]
  exact Representation.sum (hj.linear hT) Finset.univ A ha'

private theorem represent_right (hj : PhaseJets T F) (hT : T < 1) (S : Split) (ha : Poly a)
    {D : Joint} (hu : Cascade F U) (hD : ∀ v, Cascade F (fun t z => D (t,z) v)) :
    Representation T (Cascade F) (fun t z p =>
      a p * (U t (shift t z (S.left p)) * shifted D S.right t z p)) := by
  obtain ⟨n,c,hc,v,h⟩ := shifted_sum D S.right S.right_cont (fun p => (S.displacements p).2)
  let A : Fin n → Integrand := fun i t z p =>
    a p * c i p * pair S U (fun u y => D (u,y) (v i)) t z p
  have ha' (i : Fin n) : Representation T (Cascade F) (A i) :=
    hj.represent hT S (ha.mul (hc i)) hu (hD (v i))
  have he (t : ℝ) (z : Phase) (p : CollisionSpace) :
      a p * (U t (shift t z (S.left p)) * shifted D S.right t z p) = ∑ i, A i t z p := by
    rw [h,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A pair
    ring
  simp only [he]
  exact Representation.sum (hj.linear hT) Finset.univ A ha'


/-- Time differentiation propagates through one collision. -/
theorem TimeMember.collide (ht : TimeMember T F U) (hs : TimeMember T F V)
    (hj : PhaseJets T F) (h₀ : 0 < T) (hT : T < 1) (S : Split) (ha : Poly a)
    (hu : Cascade F U) (hv : Cascade F V) : TimeMember T F (bilinear S a U V) := by
  obtain ⟨D,hD,hd⟩ := joint_derivative hj h₀ hT hu ht
  obtain ⟨B,hB,hb⟩ := joint_derivative hj h₀ hT hv hs
  have hrep := hj.represent hT S ha hu hv
  have hdiff := (represent_left hj hT S ha hD hv).add
    (represent_right hj hT S ha hu hB) (hj.linear hT)
  obtain ⟨H,hH,h⟩ := hdiff.value
  refine ⟨H,hH,fun t ht z => ?_⟩
  rw [← h t (Ioo_subset_Icc_self ht) z]
  refine hrep.differentiate hdiff id (fun _ => z) (Icc_mem_nhds ht.1 ht.2) continuousAt_const ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu'
  intro p
  rw [← mul_add]
  exact ((time_shift hd hu' z (S.left p)).mul
    (time_shift hb hu' z (S.right p))).const_mul (a p)

end BoltzmannBlowup.Regular
