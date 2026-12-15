module

public import BoltzmannBlowup.Regularity.Family

/-!
# Uniform polynomial growth of the collision family

In §2.5 after `eq:product` (2.7), each phase jet has a common polynomial
Gaussian majorant. Applying the positive collision integral to majorants
of both inputs and a polynomial bound on the multiplier preserves this
property. Thus the degree and constant in `Family.growth` are independent
of the kernel, amplitude and choice of solution, even for nested collisions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannBlowup.Regular.Uniform

variable {T : ℝ} {U : Sample → Field}

/-- At radius one the width is independent of the kernel. Scaling from
this radius bounds the weight of order `n` by a polynomial of degree `2*n`
times the Gaussian used in `Tame`. -/
private theorem paper_growth (k : Kernel) (n : ℕ) {t : ℝ} (ht : t ≤ 1) (z : Phase) :
    paperWeight k n t z ≤ radialWidth Kernel.constant 1 ^ n * radius z ^ (2*n) *
      Real.exp (-(‖Y z‖ ^ 2) / 4) := by
  have hw : radialWidth k (paperRadius z) ≤ radialWidth Kernel.constant 1 * radius z ^ 2 := by
    rw [mul_comm (radialWidth Kernel.constant 1)]
    simpa only [radialWidth, Real.one_rpow] using
      radial_scale k (radius_one z) (paperRadius_pos z) zero_lt_one
        (by rw [mul_one]; exact (paperRadius_le z).1)
  have hr := radial_pos k (paperRadius_pos z)
  have hh : profile k z.2 * radialWidth k (paperRadius z) ^ n ≤
      radialWidth Kernel.constant 1 ^ n * radius z ^ (2*n) := by
    rw [pow_mul, ← mul_pow]
    exact (mul_le_of_le_one_left (pow_nonneg hr.le n) (profile_le_one k z.2)).trans
      (pow_le_pow_left₀ hr.le hw n)
  unfold paperWeight
  refine mul_le_mul hh ?_ (Real.exp_pos _).le
    ((mul_nonneg (profile_pos k z.2).le (pow_nonneg hr.le n)).trans hh)
  rw [Real.exp_le_exp]
  calc
    -((3 - t) / 4) * ‖Y z‖ ^ 2 ≤ (-(1 : ℝ) / 4) * ‖Y z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [ht]) (sq_nonneg _)
    _ = _ := by ring

/-- A polynomial Gaussian can itself serve as a tame input to a collision. -/
private theorem tame_polynomial (T C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    Tame T (fun _ z => C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4)) := by
  constructor
  · unfold radius Y
    fun_prop
  · refine ⟨C,hC,n,fun _ _ z => ?_⟩
    have hz := radius_pos z
    exact le_of_eq (abs_of_nonneg (by positivity))

/-- One tame field dominates the entire family in absolute value. For a
collision, only the majorants enter the new dominating integral. -/
private theorem family_majorant (hu : Family T U) (hT : T < 1) :
    ∃ W : Field, Tame T W ∧ ∀ b, ∀ t ∈ Icc 0 T, ∀ z, |U b t z| ≤ W t z := by
  induction hu with
  | base l =>
    obtain ⟨C,hC,h⟩ := uniform_jet hT l.length
    have hp := prod_nonneg l
    have hd := radial_pos Kernel.constant zero_lt_one
    refine ⟨_,tame_polynomial T (C * (l.map norm).prod * radialWidth Kernel.constant 1 ^ l.length)
      (by positivity) (2*l.length),fun b t ht z => ?_⟩
    refine (h b.k b.d b.hd b.hs b.f b.hf t ht l le_rfl z).trans ?_
    exact (mul_le_mul_of_nonneg_left (paper_growth b.k l.length (ht.2.trans hT.le) z)
      (mul_nonneg hC hp)).trans_eq (by simp only [mul_assoc])
  | zero => exact ⟨_,tame_zero T,fun _ _ _ _ => by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨F,hF,hf⟩ := ih₁
    obtain ⟨G,hG,hg⟩ := ih₂
    exact ⟨_,hF.add hG,fun b t ht z =>
      (abs_add_le _ _).trans (add_le_add (hf b t ht z) (hg b t ht z))⟩
  | scale r _ ih =>
    obtain ⟨F,hF,hf⟩ := ih
    refine ⟨_,hF.scale (|r|),fun b t ht z => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf b t ht z) (abs_nonneg _)
  | collide S ha _ _ ih₁ ih₂ =>
    obtain ⟨F,hF,hf⟩ := ih₁
    obtain ⟨G,hG,hg⟩ := ih₂
    obtain ⟨M,hM,m,hm⟩ := ha.bound
    let q : CollisionSpace → ℝ := fun p => M * (1 + ‖p.1‖) ^ m
    have hq : Poly q := by
      refine ⟨by unfold q; fun_prop,M,hM,m,fun p => ?_⟩
      unfold q
      exact le_of_eq (abs_of_nonneg (by positivity))
    refine ⟨_,hF.bilinear hG hT S hq,fun b t ht z => ?_⟩
    unfold Regular.bilinear
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hF.integrable hG hT S hq ht z)
      (Eventually.of_forall fun p => ?_)
    have hl := hf b t ht (shift t z (S.left p))
    have hr := hg b t ht (shift t z (S.right p))
    unfold pair
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul (hm b p)
      (mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hm b p))
  | agree _ _ he ih =>
    obtain ⟨F,hF,hf⟩ := ih
    refine ⟨F,hF,fun b t ht z => ?_⟩
    rw [he b t ht z]
    exact hf b t ht z

/-- Every expression in the collision family has a polynomial Gaussian
bound uniform in all admissible parameters on the closed pre-focus slab. -/
theorem Family.growth (hu : Family T U) (hT : T < 1) : Growth T U := by
  obtain ⟨W,hW,h⟩ := family_majorant hu hT
  obtain ⟨C,hC,n,hw⟩ := hW.bound
  exact ⟨C,hC,n,fun b t ht z => (h b t ht z).trans ((le_abs_self _).trans (hw t ht z))⟩

end BoltzmannBlowup.Regular.Uniform
