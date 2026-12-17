module

public import BoltzmannSoft.Regularity.Trace

/-!
# Gaussian bounds on arbitrary joint derivatives

Section 2.4 after `eq:product` (2.8) obtains the time derivatives by
iteration of `eq:be` (1.1). Theorem `PreFocus.joint_evaluation` represents
every evaluation of the joint Fréchet derivative by a member of the
physical collision family. Theorem `PhysicalCascade.growth` proves a
polynomial times Gaussian bound on each such member throughout a closed
slab, including both time endpoints.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T : ℝ} {f : Gas} {U : ℝ × Phase → ℝ}

private theorem norm_le_radius (p : ℝ × Phase) (ht : p.1 ∈ Icc (0:ℝ) 1) :
    ‖p‖ ≤ radius (tracePoint p).2 := by
  have h₁ : Y (tracePoint p).2 = p.2.1 + (1 - p.1) • p.2.2 := by
    simp only [tracePoint, backward_apply, Y]
    module
  have h₂ : ‖p.2.1‖ ≤ ‖Y (tracePoint p).2‖ + ‖p.2.2‖ := by
    have h := norm_sub_le (Y (tracePoint p).2) ((1 - p.1) • p.2.2)
    rw [h₁,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at h
    rw [h₁]
    exact h.trans (add_le_add_right
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)) _)
  rw [Prod.norm_def,Prod.norm_def,Real.norm_of_nonneg ht.1]
  change max p.1 (max ‖p.2.1‖ ‖p.2.2‖) ≤ 1 + ‖p.2.2‖ + ‖Y (tracePoint p).2‖
  refine max_le ?_ (max_le ?_ ?_) <;>
    linarith only [h₂,ht.2,norm_nonneg p.2.2,norm_nonneg (Y (tracePoint p).2)]

/-- A polynomial in the velocity and the transported position suffices for
every field obtained by the chain rule in physical coordinates. -/
theorem PhysicalCascade.growth (hu : PhysicalCascade (moving f) U) (hf : PreFocus k d f)
    (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
      |U p| ≤ C * radius (tracePoint p).2 ^ N * Real.exp (-(‖Y (tracePoint p).2‖ ^ 2) / 4) := by
  induction hu with
  | pull hv =>
    obtain ⟨C,hC,N,h⟩ := (hv.tame (moving_jets hf hT) hT).bound
    exact ⟨C,hC,N,fun p hp => h p.1 hp.1 (tracePoint p).2⟩
  | add _ _ ih iu =>
    obtain ⟨A,hA,m,ha⟩ := ih
    obtain ⟨B,hB,n,hb⟩ := iu
    refine ⟨A+B,by positivity,max m n,fun p hp => ?_⟩
    refine (abs_add_le ..).trans ((add_le_add (ha p hp) (hb p hp)).trans ?_)
    rw [add_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radius_one _) (le_max_left ..)) hA) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (radius_one _) (le_max_right ..)) hB) (Real.exp_pos _).le)
  | scale b _ ih =>
    obtain ⟨A,hA,m,ha⟩ := ih
    refine ⟨|b| * A,by positivity,m,fun p hp => ?_⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (ha p hp) (abs_nonneg _)).trans_eq (by ring)
  | linear L _ ih =>
    obtain ⟨A,hA,m,ha⟩ := ih
    refine ⟨‖L‖ * A,by positivity,m+1,fun p hp => ?_⟩
    have hr := norm_le_radius p ⟨hp.1.1,hp.1.2.trans hT.le⟩
    have hL : |L p| ≤ ‖L‖ * radius (tracePoint p).2 :=
      (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    rw [abs_mul,pow_succ]
    exact (mul_le_mul hL (ha p hp) (abs_nonneg _) ((abs_nonneg _).trans hL)).trans_eq (by ring)

/-- Each joint derivative on a closed slab, evaluated in fixed directions,
is represented there by a field in the same physical collision family. -/
theorem PreFocus.joint_evaluation (hf : PreFocus k d f) (h₀ : 0 < T) (hT : T < 1)
    {j : ℕ} (u : Fin j → ℝ × Phase) :
    ∃ V, PhysicalCascade (moving f) V ∧ ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
      iteratedFDerivWithin ℝ j (fun q : ℝ × Phase => f q.1 q.2.1 q.2.2)
        (Icc 0 T ×ˢ univ) p u = V p := by
  let S := Icc 0 T ×ˢ (univ : Set Phase)
  let g := fun p : ℝ × Phase => f p.1 p.2.1 p.2.2
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc h₀).prod uniqueDiffOn_univ
  have hg : ContDiffOn ℝ ∞ g S :=
    hf.regular_solution.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hT⟩,hp.2⟩)
  induction j with
  | zero => exact ⟨g,physicalCascade_self f,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨V,hV,he⟩ := ih (Fin.tail u)
    obtain ⟨D,hD,hd⟩ := hV.derivative hf h₀ hT
    refine ⟨_,hD (u 0),fun p hp => ?_⟩
    have hm := (contDiffOn_infty.mp hg (j+1)).differentiableOn_iteratedFDerivWithin (m := j)
      (by exact_mod_cast Nat.lt_succ_self j) hS p hp
    have ha := hm.hasFDerivWithinAt.continuousMultilinear_apply_const (Fin.tail u)
    have he' : EqOn (fun q => iteratedFDerivWithin ℝ j g S q (Fin.tail u)) V S := he
    have hx := ha.fderivWithin (hS p hp)
    rw [fderivWithin_congr' he' hp, (hd p hp).fderivWithin (hS p hp)] at hx
    rw [iteratedFDerivWithin_succ_apply_left]
    exact congrArg (fun L : (ℝ × Phase) →L[ℝ] ℝ => L (u 0)) hx.symm

end BoltzmannSoft.Regular
