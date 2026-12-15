module

public import BoltzmannBlowup.Regularity.SharpPhysical

/-!
# Growth bounds for all mixed space-time derivatives

In §2.5 after `eq:product` (2.7), time differentiation in physical
coordinates introduces powers of velocity. `Physical` permits affine
factors after undoing free transport. The chain rule preserves this
family, so `mixed_growth` gives polynomial Gaussian bounds at every
order, including the one-sided derivatives at time zero.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular

/-- Time and a physical phase point. -/
abbrev Point := ℝ × Phase

/-- The inverse shear including the time variable. -/
def initialPoint (p : Point) : Point := (p.1,backward p.1 p.2)

/-- Undo the shear, allowing the affine factors arising from its derivatives. -/
inductive Physical (F : Field) : (Point → ℝ) → Prop
  /-- A member of the collision family in physical coordinates. -/
  | pull {U : Field} (hu : Cascade F U) :
      Physical F (fun p => U p.1 (backward p.1 p.2))
  /-- Sum of two members of the family. -/
  | add {U V : Point → ℝ} (hu : Physical F U) (hv : Physical F V) :
      Physical F (fun p => U p + V p)
  /-- Multiplication by an affine scalar. -/
  | mul (a : ℝ) (L : Point →L[ℝ] ℝ) {U : Point → ℝ} (hu : Physical F U) :
      Physical F (fun p => (a + L p) * U p)

variable {F : Field} {T d : ℝ} {k : Kernel} {f : Gas} {U : Point → ℝ}

/-- In physical coordinates the norm of a point is bounded by the radius
of its preimage under the free shear, uniformly up to the end of the slab. -/
theorem forward_norm (p : Point) (hT : T < 1) (hp : p.1 ∈ Icc 0 T) :
    ‖p‖ ≤ radius (backward p.1 p.2) := by
  have ht := hp.2.trans hT.le
  have h := norm_sub_le (p.2.1 + (1-p.1) • p.2.2) ((1-p.1) • p.2.2)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht)] at h
  rw [Prod.norm_def,Prod.norm_def,Real.norm_of_nonneg hp.1,radius,Y_backward]
  change max p.1 (max ‖p.2.1‖ ‖p.2.2‖) ≤ 1 + ‖p.2.2‖ + ‖p.2.1 + (1-p.1) • p.2.2‖
  apply max_le
  · linarith only [ht,norm_nonneg p.2.2,norm_nonneg (p.2.1 + (1-p.1) • p.2.2)]
  · exact max_le (by linarith only [h,mul_nonneg hp.1 (norm_nonneg p.2.2)])
      (by linarith only [norm_nonneg (p.2.1 + (1-p.1) • p.2.2)])

/-- A polynomial times a Gaussian bounds every physical field in the family. -/
theorem Physical.bound (hu : Physical F U) (hj : PhaseJets T F) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ p : Point, p.1 ∈ Icc 0 T →
      |U p| ≤ C * radius (backward p.1 p.2) ^ n * Real.exp (-(‖focusY p.1 p.2.1 p.2.2‖^2)/4) := by
  induction hu with
  | pull hu =>
    obtain ⟨A,hA,n,h⟩ := (hu.tame hj hT).bound
    exact ⟨A,hA,n,fun p hp => by simpa only [Y_backward] using h p.1 hp (backward p.1 p.2)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨A,hA,m,ha⟩ := ih₁
    obtain ⟨B,hB,n,hb⟩ := ih₂
    refine ⟨A+B,by positivity,max m n,fun p hp => ?_⟩
    refine (abs_add_le _ _).trans ((add_le_add (ha p hp) (hb p hp)).trans ?_)
    rw [add_mul,add_mul]
    have hr := radius_one (backward p.1 p.2)
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (le_max_left ..)) hA) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (le_max_right ..)) hB) (Real.exp_pos _).le)
  | mul a L _ ih =>
    obtain ⟨C,hC,n,h⟩ := ih
    refine ⟨(|a| + ‖L‖) * C,by positivity,n+1,fun p hp => ?_⟩
    have hr := radius_one (backward p.1 p.2)
    have hm : |a + L p| ≤ (|a| + ‖L‖) * radius (backward p.1 p.2) := by
      rw [add_mul]
      refine (abs_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hr) ?_)
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left (forward_norm p hT hp) (norm_nonneg _))
    rw [abs_mul,pow_succ]
    exact (mul_le_mul hm (h p hp) (abs_nonneg _) ((abs_nonneg _).trans hm)).trans_eq (by ring)

/-- For a fixed space-time direction the derivative of the inverse shear
is an affine function of the evaluation point. -/
theorem initial_slope (v : Point) :
    ∃ L : Point →L[ℝ] Point, ∀ p, fderiv ℝ initialPoint p v = v + L p := by
  let tm := ContinuousLinearMap.fst ℝ ℝ Phase
  let vel := (ContinuousLinearMap.snd ℝ Vel Vel).comp (ContinuousLinearMap.snd ℝ ℝ Phase)
  let A := tm.smulRight v.2.2 + v.1 • vel
  let L : Point →L[ℝ] Point := (0 : Point →L[ℝ] ℝ).prod ((-A).prod 0)
  refine ⟨L,fun p => ?_⟩
  have h : DifferentiableAt ℝ initialPoint p := by unfold initialPoint backward; fun_prop
  have hd (a : Vel) (b : Vel) : HasDerivAt (fun r : ℝ => a + r • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  have ht : HasDerivAt (fun r : ℝ => p.1 + r • v.1) v.1 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v.1).const_add p.1
  have hv := hd p.2.2 v.2.2
  have hx := (hd p.2.1 v.2.1).sub (ht.smul hv)
  have hd' : HasLineDerivAt ℝ initialPoint (v + L p) p v := by
    simp only [zero_smul,add_zero] at hx
    have he : v + L p = (v.1,v.2.1 - (p.1 • v.2.2 + v.1 • p.2.2),v.2.2) := by
      change (v.1 + 0,v.2.1 + -(p.1 • v.2.2 + v.1 • p.2.2),v.2.2+0) = _
      rw [add_zero,add_zero,sub_eq_add_neg]
    rw [he]
    exact ht.prodMk (hx.prodMk hv)
  exact (h.hasFDerivAt.hasLineDerivAt v).unique hd'

private theorem physical_sum {ι : Type*} (s : Finset ι) (A : ι → Point → ℝ)
    (h : ∀ i, Physical F (A i)) : Physical F (fun p => ∑ i ∈ s, A i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Physical.pull Cascade.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem physical_pull_deriv {D : Point → Point →L[ℝ] ℝ}
    (hD : ∀ v, Cascade F (fun t z => D (t,z) v)) (v : Point) :
    Physical F (fun p => D (initialPoint p) (fderiv ℝ initialPoint p v)) := by
  obtain ⟨L,hL⟩ := initial_slope v
  let b := Module.finBasis ℝ Point
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let g := fun i (p : Point) => (c i v + (c i).comp L p) * D (initialPoint p) (b i)
  have hg (i) : Physical F (g i) :=
    Physical.mul (c i v) ((c i).comp L) (Physical.pull (hD (b i)))
  have he (p : Point) : D (initialPoint p) (fderiv ℝ initialPoint p v) = ∑ i, g i p := by
    rw [hL,← b.sum_repr (v + L p),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    change c i (v + L p) * _ = _
    rw [map_add]
    rfl
  simp only [he]
  exact physical_sum _ g hg

/-- Differentiation at a fixed direction preserves the physical family,
with derivatives taken within the closed slab. -/
theorem Physical.derive (hu : Physical (moving f) U) (hf : IsMildFixedPoint k d f)
    (hj : PhaseJets T (moving f)) (h₀ : 0 < T) (hT : T < 1) :
    ∃ D : Point → Point →L[ℝ] ℝ, (∀ v, Physical (moving f) (fun p => D p v)) ∧
      ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase), HasFDerivWithinAt U (D p) (Icc 0 T ×ˢ univ) p := by
  induction hu with
  | pull hu =>
    obtain ⟨D,hD,hd⟩ := (hj.linear hT).slab_rule h₀ hu
      (hu.time hf hj h₀ hT) (hu.phase_interior hj hT)
    have hs : Differentiable ℝ initialPoint := by unfold initialPoint backward; fun_prop
    have hm : MapsTo initialPoint (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
      fun _ hp => ⟨hp.1,mem_univ _⟩
    exact ⟨fun p => (D (initialPoint p)).comp (fderiv ℝ initialPoint p),
      physical_pull_deriv hD, fun p hp =>
        (hd _ (hm hp)).comp p (hs p).hasFDerivAt.hasFDerivWithinAt hm⟩
  | add _ _ ih ig =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ig
    exact ⟨fun p => A p + B p,fun v => (hA v).add (hB v),fun p hp => (ha p hp).add (hb p hp)⟩
  | @mul a L V hv ih =>
    obtain ⟨A,hA,ha⟩ := ih
    refine ⟨fun p => (a + L p) • A p + V p • L,fun v => ?_,fun p hp => ?_⟩
    · have h : Physical (moving f) (fun p => V p * L v) := by
        simpa [mul_comm] using Physical.mul (L v) 0 hv
      exact (Physical.mul a L (hA v)).add h
    · exact ((L.hasFDerivAt.const_add a).hasFDerivWithinAt).mul (ha p hp)

/-- Mixed directional derivative on the closed physical slab. -/
def mixedWithin (T : ℝ) (U : Point → ℝ) : List Point → Point → ℝ
  | [] => U
  | h :: l => fun p => fderivWithin ℝ (mixedWithin T U l) (Icc 0 T ×ˢ univ) p h

/-- Every mixed derivative of the solution has polynomial growth times
a fixed Gaussian on the whole slab, including time zero. -/
theorem mixed_growth (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : Point => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (h₀ : 0 < T) (hT : T < 1) (l : List Point) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ p : Point, p.1 ∈ Icc 0 T →
      |mixedWithin T (fun q => f q.1 q.2.1 q.2.2) l p| ≤
        C * radius (backward p.1 p.2) ^ n * Real.exp (-(‖focusY p.1 p.2.1 p.2.2‖^2)/4) := by
  let G := fun q : Point => f q.1 q.2.1 q.2.2
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set Phase)
  have hj := moving_jets hf hc hT
  have h (a : List Point) : ∃ V, Physical (moving f) V ∧ EqOn (mixedWithin T G a) V S := by
    induction a with
    | nil =>
      refine ⟨_,Physical.pull (cascade_self _),fun p _ => ?_⟩
      simp only [mixedWithin,G,moving,backward,sub_add_cancel]
    | cons v a ih =>
      obtain ⟨V,hV,he⟩ := ih
      obtain ⟨D,hD,hd⟩ := hV.derive hf hj h₀ hT
      have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc h₀).prod uniqueDiffOn_univ
      refine ⟨_,hD v,fun p hp => ?_⟩
      exact congrArg (fun A : Point →L[ℝ] ℝ => A v)
        (((hd p hp).congr he (he hp)).fderivWithin (hu p hp))
  obtain ⟨V,hV,he⟩ := h l
  obtain ⟨C,hC,n,hb⟩ := hV.bound hj hT
  refine ⟨C,hC,n,fun p hp => ?_⟩
  exact (congrArg abs (he (show p ∈ S from ⟨hp,mem_univ _⟩))).trans_le (hb p hp)

end BoltzmannBlowup.Regular
