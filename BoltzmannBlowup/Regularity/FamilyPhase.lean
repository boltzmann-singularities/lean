module

public import BoltzmannBlowup.Regularity.Family

/-!
# Uniform phase differentiation of the collision family

In §2.5 after `eq:product` (2.7), phase differentiation falls on the
two shifted inputs of a collision. `FamilyRep` keeps a single expression
for the integral across the whole parameter range. At each sample,
`Representation.differentiate` justifies differentiation under the
integral. Applying this to the mild equation gives a common representative
of the time derivative of each phase jet.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannBlowup.Regular.Uniform

/-- Relative speed to any admissible power is bounded by one plus relative speed. -/
theorem CommonPoly.multiplier : CommonPoly (fun b => Regular.multiplier b.k) := by
  refine ⟨fun b => (poly_multiplier b.k).cont,1,zero_le_one,1,fun b p => ?_⟩
  rw [pow_one,one_mul,Regular.multiplier,abs_of_nonneg (speed_nonneg b.k _)]
  refine (speed_le_bracket b.k p.1).trans ?_
  nlinarith only [bracket_sq p.1,bracket_pos p.1,norm_nonneg p.1]

/-- A fixed polynomially bounded coefficient preserves the common growth bound. -/
theorem CommonPoly.mul {a : Sample → CollisionSpace → ℝ} (ha : CommonPoly a)
    {c : CollisionSpace → ℝ} (hc : Poly c) : CommonPoly (fun b p => a b p * c p) := by
  obtain ⟨A,hA,m,hm⟩ := ha.bound
  obtain ⟨B,hB,n,hn⟩ := hc.bound
  refine ⟨fun b => (ha.cont b).mul hc.cont,A*B,by positivity,m+n,fun b p => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hm b p) (hn p) (abs_nonneg _) (by positivity)

/-- Integrands with local domination at each sample and a common expression
for their integrals on the slab. -/
structure FamilyRep (T : ℝ) (A : Sample → Integrand) : Prop where
  /-- Absolute convergence and domination for each fixed solution. -/
  single : ∀ b : Sample, Representation T (Cascade b.F) (A b)
  /-- The same collision expression represents all the integrals. -/
  value : ∃ H, Family T H ∧ ∀ b, ∀ t ∈ Icc 0 T, ∀ z,
    (∫ p, A b t z p ∂collisionMeasure) = H b t z

variable {T : ℝ} {U V : Sample → Field} {a : Sample → CollisionSpace → ℝ}
    {A B : Sample → Integrand}

/-- A single weighted collision has a common representative. -/
theorem FamilyRep.atom (hT : T < 1) (S : Split) (ha : CommonPoly a)
    (hu : Family T U) (hv : Family T V) :
    FamilyRep T (fun b t z p => a b p * pair S (U b) (V b) t z p) :=
  ⟨fun b => (b.jets hT).represent hT S (ha.single b) (hu.single b) (hv.single b),
    _,.collide S ha hu hv,fun _ _ _ _ => rfl⟩

/-- Common integral representatives add by absolute convergence. -/
theorem FamilyRep.add (hA : FamilyRep T A) (hB : FamilyRep T B) (hT : T < 1) :
    FamilyRep T (fun b t z p => A b t z p + B b t z p) := by
  refine ⟨fun b => (hA.single b).add (hB.single b) ((b.jets hT).linear hT),?_⟩
  obtain ⟨F,hF,hf⟩ := hA.value
  obtain ⟨G,hG,hg⟩ := hB.value
  refine ⟨_,hF.add hG,fun b t ht z => ?_⟩
  rw [integral_add ((hA.single b).integrable _ ht z) ((hB.single b).integrable _ ht z),
    hf b t ht z,hg b t ht z]

/-- Finite sums retain one expression for every parameter. -/
theorem FamilyRep.sum {ι : Type*} (hT : T < 1) (s : Finset ι)
    (A : ι → Sample → Integrand) (h : ∀ i, FamilyRep T (A i)) :
    FamilyRep T (fun b t z p => ∑ i ∈ s, A i b t z p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => ?_,_,.zero,fun _ _ _ _ => by simp⟩
    exact ⟨fun _ _ _ => integrable_zero _ _ _,fun _ => ⟨_,integrable_zero _ _ _,
      fun _ _ _ _ _ => by simp⟩,_,.zero,fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih hT

/-- A phase derivative in a fixed direction has a common representative
on the closed slab, including both time endpoints. -/
theorem Family.phase (hu : Family T U) (hT : T < 1) : PhaseMember T U := by
  intro v
  induction hu with
  | base l => exact ⟨_,.base (v::l),fun b => (b.jets hT).deriv l v⟩
  | zero => exact ⟨_,.zero,fun _ _ _ _ => hasDerivAt_const _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    refine ⟨_,.add hu' hv',fun b t ht z => ?_⟩
    have h₁ := hd b t ht z
    have h₂ := hg b t ht z
    unfold HasLineDerivAt at h₁ h₂
    exact h₁.add h₂
  | scale r _ ih =>
    obtain ⟨U',hu',hd⟩ := ih
    refine ⟨_,.scale r hu',fun b t ht z => ?_⟩
    have h₁ := hd b t ht z
    unfold HasLineDerivAt at h₁
    exact h₁.const_mul r
  | @collide S a ha U V hu hv ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    have hrep := FamilyRep.atom hT S ha hu hv
    have hdiff := (FamilyRep.atom hT S ha hu' hv).add (FamilyRep.atom hT S ha hu hv') hT
    obtain ⟨H,hH,h⟩ := hdiff.value
    refine ⟨H,hH,fun b t ht z => ?_⟩
    have hd' := (hrep.single b).differentiate (hdiff.single b) (fun _ => t) (fun r => z + r • v)
      (x := 0) (Eventually.of_forall fun _ => ht) (by fun_prop)
      (Eventually.of_forall fun s => pair_phase (hd b t ht) (hg b t ht) S (a b) z s)
    rw [zero_smul,add_zero,h b t ht z] at hd'
    exact hd'
  | agree _ _ he ih =>
    obtain ⟨W,hW,hw⟩ := ih
    refine ⟨W,hW,fun b t ht z => ?_⟩
    rw [funext (he b t ht)]
    exact hw b t ht z

private theorem family_collision : Family T (fun b => collision b.k b.F) := by
  have hF : Family T (fun b => b.F) := .base []
  have h (S : Split) := Family.collide S CommonPoly.multiplier hF hF
  simpa only [collision,neg_one_mul,sub_eq_add_neg,Pi.sub_def,Pi.neg_def,Pi.add_def]
    using (h outgoing).add (.scale (-1) (h incoming))

private theorem family_integrated (h₀ : 0 < T) (hT : T < 1) (l : List Phase) :
    ∃ W, Family T W ∧ ∀ b : Sample, ∀ t ∈ Icc 0 T, ∀ z, jet b.F l t z =
      jet b.F l 0 z + ∫ u in Icc 0 t, W b u z := by
  induction l with
  | nil =>
    refine ⟨_,family_collision,fun b t ht z => ?_⟩
    have h : moving b.f 0 z = datum b.k b.d z.1 z.2 := by
      simp only [moving,zero_smul,add_zero,b.hf.initial]
    change moving b.f t z = moving b.f 0 z + _
    rw [h]
    exact moving_equation b.hf ⟨ht.1,ht.2.trans (by linarith only [hT])⟩ z
  | cons v l ih =>
    obtain ⟨W,hW,hw⟩ := ih
    obtain ⟨V,hV,hv⟩ := hW.phase hT v
    exact ⟨V,hV,fun b => integral_phase_swap h₀ (hW.tame hT b).cont (hV.tame hT b).cont
      (hw b) ((b.jets hT).deriv l v) (hv b)⟩

/-- Differentiate the integrated phase jet equation in time on the open slab. -/
theorem family_jet_equation (h₀ : 0 < T) (hT : T < 1) (l : List Phase) :
    TimeField T (fun b => jet b.F l) := by
  obtain ⟨W,hW,hw⟩ := family_integrated h₀ hT l
  exact ⟨W,hW,fun b => integral_time_deriv (hW.tame hT b).cont (hw b)⟩

end BoltzmannBlowup.Regular.Uniform
