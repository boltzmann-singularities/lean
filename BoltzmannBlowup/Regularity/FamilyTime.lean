module

public import BoltzmannBlowup.Regularity.FamilySlab

/-!
# Time differentiation with common collision multipliers

In §2.5 after `eq:product` (2.7), differentiating a displaced input
introduces the relative velocity into the direction of differentiation.
The expansion in `time_coefficients` uses the same directions and
coefficients for all samples. Absorbing those coefficients into the
collision multipliers preserves their common polynomial bounds.
`Family.time` propagates this property through nested collisions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Regular.Uniform

variable {T : ℝ} {U V : Sample → Field} {a : Sample → CollisionSpace → ℝ}

/-- Joint derivative fields indexed by the admissible samples. -/
private abbrev Joint := Sample → Point → Point →L[ℝ] ℝ

private theorem joint_derivative (hu : Family T U) (h₀ : 0 < T) (hT : T < 1)
    (ht : TimeField T U) :
    ∃ D : Joint, (∀ v, Family T (fun b t z => D b (t,z) v)) ∧
      ∀ b, ∀ t ∈ Ioo 0 T, ∀ z : Phase,
        HasFDerivAt (fun q : Point => U b q.1 q.2) (D b (t,z)) (t,z) := by
  obtain ⟨D,hD,hd⟩ := hu.derivative h₀ hT ht
  exact ⟨D,hD,fun b t ht z =>
    (hd b (t,z) ⟨Ioo_subset_Icc_self ht,mem_univ _⟩).hasFDerivAt (slab_mem_nhds ht z)⟩

/-- Evaluate the joint derivative along a displaced input. -/
private def shifted (D : Joint) (w : CollisionSpace → Vel) : Sample → Integrand :=
  fun b t z p => D b (t,shift t z (w p)) (1, -(w p), 0)

private theorem shifted_sum (D : Joint) (w : CollisionSpace → Vel)
    (hw : Continuous w) (hW : ∀ p, ‖w p‖ ≤ ‖p.1‖) :
    ∃ n : ℕ, ∃ c : Fin n → CollisionSpace → ℝ, (∀ i, Poly (c i)) ∧
      ∃ v : Fin n → Point, ∀ b t z p, shifted D w b t z p =
        ∑ i, c i p * D b (t,shift t z (w p)) (v i) := by
  obtain ⟨n,c,hc,v,hv⟩ := time_coefficients w hw hW
  refine ⟨n,c,hc,v,fun b t z p => ?_⟩
  simp only [shifted,hv p,map_sum,map_smul,smul_eq_mul]

private theorem represent_left (hT : T < 1) (S : Split) (ha : CommonPoly a)
    {D : Joint} (hD : ∀ v, Family T (fun b t z => D b (t,z) v)) (hv : Family T V) :
    FamilyRep T (fun b t z p =>
      a b p * (shifted D S.left b t z p * V b t (shift t z (S.right p)))) := by
  obtain ⟨n,c,hc,v,h⟩ := shifted_sum D S.left S.left_cont (fun p => (S.displacements p).1)
  let A : Fin n → Sample → Integrand := fun i b t z p =>
    a b p * c i p * pair S (fun u y => D b (u,y) (v i)) (V b) t z p
  have ha' (i : Fin n) : FamilyRep T (A i) :=
    FamilyRep.atom hT S (ha.mul (hc i)) (hD (v i)) hv
  have he (b : Sample) (t : ℝ) (z : Phase) (p : CollisionSpace) :
      a b p * (shifted D S.left b t z p * V b t (shift t z (S.right p))) =
        ∑ i, A i b t z p := by
    rw [h,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A pair
    ring
  simp only [he]
  exact FamilyRep.sum hT Finset.univ A ha'

private theorem represent_right (hT : T < 1) (S : Split) (ha : CommonPoly a)
    {D : Joint} (hu : Family T U) (hD : ∀ v, Family T (fun b t z => D b (t,z) v)) :
    FamilyRep T (fun b t z p =>
      a b p * (U b t (shift t z (S.left p)) * shifted D S.right b t z p)) := by
  obtain ⟨n,c,hc,v,h⟩ := shifted_sum D S.right S.right_cont (fun p => (S.displacements p).2)
  let A : Fin n → Sample → Integrand := fun i b t z p =>
    a b p * c i p * pair S (U b) (fun u y => D b (u,y) (v i)) t z p
  have ha' (i : Fin n) : FamilyRep T (A i) :=
    FamilyRep.atom hT S (ha.mul (hc i)) hu (hD (v i))
  have he (b : Sample) (t : ℝ) (z : Phase) (p : CollisionSpace) :
      a b p * (U b t (shift t z (S.left p)) * shifted D S.right b t z p) =
        ∑ i, A i b t z p := by
    rw [h,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A pair
    ring
  simp only [he]
  exact FamilyRep.sum hT Finset.univ A ha'

/-- Both terms of the product rule have common representatives. Integrating
this sum gives the time derivative of the collision for each sample. -/
theorem TimeField.collide (ht : TimeField T U) (hs : TimeField T V)
    (h₀ : 0 < T) (hT : T < 1) (S : Split) (ha : CommonPoly a)
    (hu : Family T U) (hv : Family T V) :
    TimeField T (fun b => bilinear S (a b) (U b) (V b)) := by
  obtain ⟨D,hD,hd⟩ := joint_derivative hu h₀ hT ht
  obtain ⟨B,hB,hb⟩ := joint_derivative hv h₀ hT hs
  have hrep := FamilyRep.atom hT S ha hu hv
  have hdiff := (represent_left hT S ha hD hv).add (represent_right hT S ha hu hB) hT
  obtain ⟨H,hH,h⟩ := hdiff.value
  refine ⟨H,hH,fun b t ht z => ?_⟩
  rw [← h b t (Ioo_subset_Icc_self ht) z]
  refine (hrep.single b).differentiate (hdiff.single b) id (fun _ => z)
    (Icc_mem_nhds ht.1 ht.2) continuousAt_const ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu'
  intro p
  rw [← mul_add]
  exact ((time_shift (hd b) hu' z (S.left p)).mul
    (time_shift (hb b) hu' z (S.right p))).const_mul (a b p)

/-- Interior time differentiation preserves the common family. Each
derivative representative is continuous up to both slab endpoints. -/
theorem Family.time (hu : Family T U) (h₀ : 0 < T) (hT : T < 1) : TimeField T U := by
  induction hu with
  | base l => exact family_jet_equation h₀ hT l
  | zero => exact ⟨_,.zero,fun _ _ _ _ => hasDerivAt_const _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    exact ⟨_,.add hu' hv',fun b t ht z => (hd b t ht z).add (hg b t ht z)⟩
  | scale r _ ih =>
    obtain ⟨U',hu',hd⟩ := ih
    exact ⟨_,.scale r hu',fun b t ht z => (hd b t ht z).const_mul r⟩
  | collide S ha hu hv ih₁ ih₂ => exact ih₁.collide ih₂ h₀ hT S ha hu hv
  | agree _ _ he ih =>
    obtain ⟨V,hV,hd⟩ := ih
    refine ⟨V,hV,fun b t ht z => (hd b t ht z).congr_of_eventuallyEq ?_⟩
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact he b u hu z

end BoltzmannBlowup.Regular.Uniform
