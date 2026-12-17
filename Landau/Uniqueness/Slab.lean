module

public import Landau.Uniqueness.Hessian
public import Landau.Uniqueness.Interior
public import Landau.Data.Radial

/-!
# Uniform bounds on a slab ending before focusing

Section 4.1. The time singularity in `eq:kernel` is bounded on a closed
slab [0,T], T < 1. We collect the comparison hypotheses at one height
A, using the two Y derivatives from `eq:weight` and `eq:norm` only on
the reference functions. The competitor needs no derivative estimates.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau.Uniqueness

/-- The free profile at unit amplitude, in physical variables. -/
def profile (t : ℝ) (x v : Vel) := P (x + (1 - t) • v) v

/-- The comparison profile is strictly positive. -/
theorem profile_pos (t : ℝ) (x v : Vel) : 0 < profile t x v := P_pos _ _

/-- The normalisation of the initial datum gives an upper bound by one. -/
theorem profile_le_one (t : ℝ) (x v : Vel) : profile t x v ≤ 1 :=
  (P_le_B _ _).trans (B_le_one (one_le_bracket v))

/-- Profile regularity required for the maximum principle. -/
theorem profile_velocity (t : ℝ) (x : Vel) : ContDiff ℝ 2 (profile t x) :=
  (velocity_slice_smooth (P_contDiff.of_le le_top) x (1 - t)).of_le (by simp)

/-- The free profile vanishes at spatial infinity, uniformly in the moving frame. -/
theorem norm_mul_P_le_one (q : Phase) : ‖q‖ * P q.1 q.2 ≤ 1 := by
  have hp := (P_pos q.1 q.2).le
  rw [Prod.norm_def, max_mul_of_nonneg _ _ hp]
  refine max_le ?_ ((le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) hp)
    (one_le_D (one_le_bracket _))).trans (norm_mul_P_mul_D_le_one _ _))
  have hb := (mul_le_of_le_one_left (Phi_pos (D (bracket q.2) • q.1)).le
    (B_le_one (one_le_bracket q.2))).trans (Phi_le_one _)
  have he : ‖q.1‖ ≤ Real.exp (bracket q.1 - 1) := (norm_le_bracket _).trans
    (by simpa using Real.add_one_le_exp (bracket q.1 - 1))
  have h : P q.1 q.2 ≤ Real.exp (1 - bracket q.1) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hb
  exact (mul_le_mul he h hp (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf; simp)

/-- Uniform estimates on a slab for the reference solution f and competitor h. -/
structure Slab (ε T A : ℝ) (h f : Gas) : Prop where
  /-- The terminal time precedes focusing. -/
  time : T ∈ Ico (0 : ℝ) 1
  /-- The common bound is positive. -/
  pos : 0 < A
  /-- The competitor may merely be continuous at the initial time. -/
  left : CompetitorInterior ε h
  /-- The reference solution is also in the comparison class. -/
  right : Competitor ε f
  /-- Pointwise upper bound for the competitor. -/
  left_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, h t x v ≤ A * profile t x v
  /-- Pointwise upper bound for the reference solution. -/
  right_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, f t x v ≤ A * profile t x v
  /-- The two local derivative costs are paid by the Coulomb potential. -/
  kernel : ∀ t ∈ Icc (0 : ℝ) T, ∀ y v,
    lam (1 - t) y v ^ 2 * potential (1 - t) y v ≤ A
  /-- Velocity Hessian of the free profile. -/
  base : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v i j,
    |fderiv ℝ (fderiv ℝ (profile t x)) v (basisVec i) (basisVec j)| ≤
      A * profile t x v * lam (1 - t) (x + (1 - t) • v) v ^ 2
  /-- Velocity Hessian of the reference solution. -/
  reference : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v i j,
    |fderiv ℝ (fderiv ℝ (f t x)) v (basisVec i) (basisVec j)| ≤
      A * profile t x v * lam (1 - t) (x + (1 - t) • v) v ^ 2

variable {ε T A t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {h f : Gas}

/-- Restrict the pre-focusing interval to a compact slab. -/
theorem before (hT : T ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) :
    t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩

/-- Range of the remaining time. -/
theorem remaining (ht : t ∈ Ico (0 : ℝ) 1) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
  ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩

private theorem kernel_uniform (hT : T ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T)
    (y v : Vel) :
    lam (1 - t) y v ^ 2 * potential (1 - t) y v ≤ kernelConstant * Lambda (1 - T) := by
  have hs := remaining (before hT ht)
  refine (kernel_rate_le hs _ _).trans (mul_le_mul_of_nonneg_left
    ((Bernstein.rate_le_lambda hs _).trans ?_) kernelConstant_pos.le)
  exact Real.log_le_log (div_pos (Real.exp_pos _) hs.1)
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr hT.2) (sub_le_sub_left ht.2 1))

private theorem y_hessian {s N : ℝ} {F : Phase → ℝ} (hs : 0 ≤ s) (hN : 0 ≤ N)
    (hF : ContDiff ℝ ∞ F) (hn : NormBound 2 s N F) (q : Phase) (i j : Fin 3) :
    |fderiv ℝ (fderiv ℝ F) q (yDir s i) (yDir s j)| ≤
      4 * N * P q.1 q.2 * lam s q.1 q.2 ^ 2 := by
  simpa only [Bernstein.mixed_zero, Bernstein.pWeight, Bernstein.wCount_empty,
    weight, pow_zero, mul_one] using Bernstein.abs_hessian_mixed_le
      (n := 0) Fin.elim0 hs hN hF hn q i j

/-- Every competitor and controlled solution satisfy the estimates above. -/
theorem slab_exists_interior (hg : Controlled ε C g) (hh : CompetitorInterior ε h)
    (hT : T ∈ Ico (0 : ℝ) 1) :
    ∃ A : ℝ, Slab ε T A h (physical ε g) := by
  obtain ⟨a, ha⟩ := hh.bound T hT
  obtain ⟨b, hb⟩ := hg.competitor.bound T hT
  obtain ⟨c, hc, hcp⟩ := normBound_P 2
  obtain ⟨A, hA, haA, hbA, hkA, hcA, hgA⟩ :
      ∃ A : ℝ, 0 < A ∧ a ≤ A ∧ b ≤ A ∧ kernelConstant * Lambda (1 - T) ≤ A ∧
        4 * c ≤ A ∧ ε * (4 * C 2) ≤ A := by
    refine ⟨max 1 (max a (max b (max (kernelConstant * Lambda (1 - T))
      (max (4 * c) (ε * (4 * C 2)))))), ?_⟩
    simp
  refine ⟨A, hT, hA, hh, hg.competitor,
    fun t ht x v => (ha t ht x v).trans (mul_le_mul_of_nonneg_right haA (P_pos _ _).le),
    fun t ht x v => (hb t ht x v).trans (mul_le_mul_of_nonneg_right hbA (P_pos _ _).le),
    fun t ht y v => (kernel_uniform hT ht y v).trans hkA, ?_, ?_⟩
  · intro t ht x v i j
    have hs := remaining (before hT ht)
    have hd : ContDiff ℝ ∞ (fun z : Phase => P z.1 z.2) := P_contDiff.of_le le_top
    have he := velocity_slice_hessian hd x (1 - t) v (basisVec i) (basisVec j)
    unfold profile
    rw [he]
    exact (y_hessian hs.1.le hc hd (hcp _ hs.1.le hs.2) _ i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcA (P_pos _ _).le) (sq_nonneg _))
  · intro t ht x v i j
    have ht' := before hT ht
    have hs := remaining ht'
    have he := y_hessian hs.1.le (zero_le_one.trans (hg.one_le 2))
      (hg.smooth _ ht') (hg.norm 2 t ht') (x + (1 - t) • v, v) i j
    rw [physical_hessian (hg.smooth _ ht'), abs_mul, abs_of_pos hg.pos]
    refine (mul_le_mul_of_nonneg_left he hg.pos.le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgA (P_pos _ _).le)
      (sq_nonneg _)

/-- Slab estimates for competitors also solving the PDE at zero. -/
theorem slab_exists (hg : Controlled ε C g) (hh : Competitor ε h) (hT : T ∈ Ico (0 : ℝ) 1) :
    ∃ A : ℝ, Slab ε T A h (physical ε g) :=
  slab_exists_interior hg hh.toInterior hT

end Landau.Uniqueness
