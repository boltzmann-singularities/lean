module

public import BoltzmannBlowup.Regularity.FamilyGrowth
public import BoltzmannBlowup.Regularity.FamilyTime

/-!
# Common bounds for mixed derivatives in physical coordinates

After `eq:product` (2.7) in §2.5 the derivatives involving time
are bounded by a polynomial times a Gaussian. The inverse shear
contributes affine factors independent of the solution. The class
`PhysicalFamily` keeps those factors explicit and `PhysicalFamily.derive`
proves closure under differentiation. In `mixed_growth_uniform` both the
degree and the coefficient of the polynomial are independent of the
kernel, amplitude and solution.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular.Uniform

/-- Common expressions after undoing the shear, including its derivative factors. -/
inductive PhysicalFamily (T : ℝ) : (Sample → Point → ℝ) → Prop
  /-- Pull a common collision expression back to physical coordinates. -/
  | pull {U : Sample → Field} (hu : Family T U) :
      PhysicalFamily T (fun b p => U b p.1 (backward p.1 p.2))
  /-- Sum of two expressions. -/
  | add {U V : Sample → Point → ℝ} (hu : PhysicalFamily T U) (hv : PhysicalFamily T V) :
      PhysicalFamily T (fun b p => U b p + V b p)
  /-- Multiplication by a common affine scalar. -/
  | mul (a : ℝ) (L : Point →L[ℝ] ℝ) {U : Sample → Point → ℝ} (hu : PhysicalFamily T U) :
      PhysicalFamily T (fun b p => (a + L p) * U b p)

variable {T : ℝ} {U : Sample → Point → ℝ}

/-- One polynomial and one Gaussian bound a physical expression at all parameters. -/
theorem PhysicalFamily.bound (hu : PhysicalFamily T U) (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ b : Sample, ∀ p : Point, p.1 ∈ Icc 0 T →
      |U b p| ≤ C * radius (backward p.1 p.2) ^ n * Real.exp (-(‖focusY p.1 p.2.1 p.2.2‖^2)/4) := by
  induction hu with
  | pull hu =>
    obtain ⟨A,hA,n,h⟩ := hu.growth hT
    exact ⟨A,hA,n,fun b p hp => by simpa only [Y_backward] using h b p.1 hp (backward p.1 p.2)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨A,hA,m,ha⟩ := ih₁
    obtain ⟨B,hB,n,hb⟩ := ih₂
    refine ⟨A+B,by positivity,max m n,fun b p hp => ?_⟩
    refine (abs_add_le _ _).trans ((add_le_add (ha b p hp) (hb b p hp)).trans ?_)
    rw [add_mul,add_mul]
    have hr := radius_one (backward p.1 p.2)
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (le_max_left ..)) hA) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (le_max_right ..)) hB) (Real.exp_pos _).le)
  | mul a L _ ih =>
    obtain ⟨C,hC,n,h⟩ := ih
    refine ⟨(|a| + ‖L‖) * C,by positivity,n+1,fun b p hp => ?_⟩
    have hr := radius_one (backward p.1 p.2)
    have hm : |a + L p| ≤ (|a| + ‖L‖) * radius (backward p.1 p.2) := by
      rw [add_mul]
      refine (abs_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hr) ?_)
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left (forward_norm p hT hp) (norm_nonneg _))
    rw [abs_mul,pow_succ]
    exact (mul_le_mul hm (h b p hp) (abs_nonneg _) ((abs_nonneg _).trans hm)).trans_eq (by ring)

private theorem family_sum {ι : Type*} (s : Finset ι) (A : ι → Sample → Point → ℝ)
    (h : ∀ i, PhysicalFamily T (A i)) : PhysicalFamily T (fun b p => ∑ i ∈ s, A i b p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact PhysicalFamily.pull Family.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem pullback_direction {D : Sample → Point → Point →L[ℝ] ℝ}
    (hD : ∀ v, Family T (fun b t z => D b (t,z) v)) (v : Point) :
    PhysicalFamily T (fun b p => D b (initialPoint p) (fderiv ℝ initialPoint p v)) := by
  obtain ⟨L,hL⟩ := initial_slope v
  let e := Module.finBasis ℝ Point
  let c := fun i => LinearMap.toContinuousLinearMap (e.coord i)
  let g := fun i (b : Sample) (p : Point) =>
    (c i v + (c i).comp L p) * D b (initialPoint p) (e i)
  have hg (i) : PhysicalFamily T (g i) :=
    PhysicalFamily.mul (c i v) ((c i).comp L) (PhysicalFamily.pull (hD (e i)))
  have he (b : Sample) (p : Point) :
      D b (initialPoint p) (fderiv ℝ initialPoint p v) = ∑ i, g i b p := by
    rw [hL,← e.sum_repr (v + L p),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    change c i (v + L p) * _ = _
    rw [map_add]
    rfl
  simp only [he]
  exact family_sum _ g hg

/-- Differentiating on the closed slab keeps the same algebraic expression
for every parameter at a fixed direction. -/
theorem PhysicalFamily.derive (hu : PhysicalFamily T U) (h₀ : 0 < T) (hT : T < 1) :
    ∃ D : Sample → Point → Point →L[ℝ] ℝ, (∀ v, PhysicalFamily T (fun b p => D b p v)) ∧
      ∀ b, ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
        HasFDerivWithinAt (U b) (D b p) (Icc 0 T ×ˢ univ) p := by
  induction hu with
  | pull hu =>
    obtain ⟨D,hD,hd⟩ := hu.derivative h₀ hT (hu.time h₀ hT)
    have hs : Differentiable ℝ initialPoint := by unfold initialPoint backward; fun_prop
    have hm : MapsTo initialPoint (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
      fun _ hp => ⟨hp.1,mem_univ _⟩
    exact ⟨fun b p => (D b (initialPoint p)).comp (fderiv ℝ initialPoint p),
      pullback_direction hD, fun b p hp =>
        (hd b _ (hm hp)).comp p (hs p).hasFDerivAt.hasFDerivWithinAt hm⟩
  | add _ _ ih ig =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := ig
    exact ⟨fun b p => A b p + B b p,fun v => (hA v).add (hB v),
      fun b p hp => (ha b p hp).add (hb b p hp)⟩
  | @mul a L V hv ih =>
    obtain ⟨A,hA,ha⟩ := ih
    refine ⟨fun b p => (a + L p) • A b p + V b p • L,fun v => ?_,fun b p hp => ?_⟩
    · have h : PhysicalFamily T (fun b p => V b p * L v) := by
        simpa [mul_comm] using PhysicalFamily.mul (L v) 0 hv
      exact (PhysicalFamily.mul a L (hA v)).add h
    · exact ((L.hasFDerivAt.const_add a).hasFDerivWithinAt).mul (ha b p hp)

/-- For a prescribed list of space-time directions the polynomial bound
is uniform in every admissible kernel, amplitude and fixed point, up to
both time endpoints of the pre-focus slab. -/
theorem mixed_growth_uniform {T : ℝ} (h₀ : 0 < T) (hT : T < 1) (l : List Point) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ b : Sample, ∀ p : Point, p.1 ∈ Icc 0 T →
      |mixedWithin T (fun q => b.f q.1 q.2.1 q.2.2) l p| ≤
        C * radius (backward p.1 p.2) ^ n * Real.exp (-(‖focusY p.1 p.2.1 p.2.2‖^2)/4) := by
  let G := fun (b : Sample) (q : Point) => b.f q.1 q.2.1 q.2.2
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set Phase)
  have h (a : List Point) : ∃ V, PhysicalFamily T V ∧
      ∀ b, EqOn (mixedWithin T (G b) a) (V b) S := by
    induction a with
    | nil =>
      have hm : Family T (fun b => moving b.f) := Family.base []
      refine ⟨_,PhysicalFamily.pull hm,fun b p _ => ?_⟩
      simp only [mixedWithin,G,moving,backward,sub_add_cancel]
    | cons v a ih =>
      obtain ⟨V,hV,he⟩ := ih
      obtain ⟨D,hD,hd⟩ := hV.derive h₀ hT
      have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc h₀).prod uniqueDiffOn_univ
      refine ⟨_,hD v,fun b p hp => ?_⟩
      exact congrArg (fun A : Point →L[ℝ] ℝ => A v)
        (((hd b p hp).congr (he b) (he b hp)).fderivWithin (hu p hp))
  obtain ⟨V,hV,he⟩ := h l
  obtain ⟨C,hC,n,hb⟩ := hV.bound hT
  refine ⟨C,hC,n,fun b p hp => ?_⟩
  exact (congrArg abs (he b (show p ∈ S from ⟨hp,mem_univ _⟩))).trans_le (hb b p hp)

end BoltzmannBlowup.Regular.Uniform
