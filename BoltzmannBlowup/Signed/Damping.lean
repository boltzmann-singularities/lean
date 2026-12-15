module

public import BoltzmannBlowup.Signed.Regularity

/-!
# Uniform estimates for the signed derivative induction

For §2.5 after `eq:product` (2.7), `paper_damping_integral` integrates the
relative speed bound with the exact Gaussian rate of the paper. The free
term estimate `paper_initial_bound` and the comparison `paper_sharp`
use constants depending only on the derivative order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Regular

private theorem absorb_paper_speed (C y : ℝ) :
    C * (1 + y) ≤ (dampingRate C + y ^ 2 / 4) / 2 := by
  unfold dampingRate
  nlinarith only [sq_nonneg (y / 2 - 2 * C)]

private theorem paper_damping_primitive (k : Kernel) (n : ℕ) (K : ℝ) (z : Phase) (u : ℝ) :
    HasDerivAt (fun t => Real.exp (K * t) * paperWeight k n t z)
      ((K + ‖Y z‖ ^ 2 / 4) * (Real.exp (K * u) * paperWeight k n u z)) u := by
  have h₁ := ((hasDerivAt_id' u).const_mul K).exp
  have h₂ := ((((hasDerivAt_id' u).const_sub 3).div_const 4).neg.mul_const (‖Y z‖ ^ 2)).exp
  unfold paperWeight
  convert! h₁.fun_mul (h₂.const_mul (profile k z.2 * radialWidth k (paperRadius z) ^ n)) using 1
  simp only [Pi.neg_apply]
  ring

/-- The time integral absorbs the relative speed and contracts the coefficient
of the order-`n` derivative estimate by one half. -/
theorem paper_damping_integral {k : Kernel} {n : ℕ} {C B D P t : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (z : Phase) {F : ℝ → ℝ}
    (hf : ∀ u ∈ Icc 0 t, |F u| ≤
      C * (D * Real.exp (dampingRate C * u) + B) * P * ((1 + ‖Y z‖) * paperWeight k n u z)) :
    |∫ u in Icc 0 t, F u| ≤
      (D + B) / 2 * Real.exp (dampingRate C * t) * P * paperWeight k n t z := by
  let K := dampingRate C
  let E := fun u => Real.exp (K * u) * paperWeight k n u z
  let G := fun u => (K + ‖Y z‖ ^ 2 / 4) * E u
  have hK := damping_nonneg hC
  have hE (u : ℝ) : 0 < E u := mul_pos (Real.exp_pos _) (paperWeight_pos ..)
  have hG : Continuous G := by unfold G E paperWeight; fun_prop
  have hprim : (∫ u in Icc 0 t, G u) ≤ E t := by
    have hd : ∀ u ∈ uIcc 0 t, HasDerivAt E (G u) u :=
      fun u _ => paper_damping_primitive k n K z u
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hG.intervalIntegrable ..)]
    exact sub_le_self _ (hE _).le
  let L := (D + B) / 2 * P
  have hL : 0 ≤ L := by unfold L; positivity
  have hbound (u : ℝ) (hu : u ∈ Icc 0 t) : ‖F u‖ ≤ L * G u := by
    have h₁ : 1 ≤ Real.exp (K * u) := Real.one_le_exp_iff.mpr (mul_nonneg hK hu.1)
    have h₂ : D * Real.exp (K * u) + B ≤ (D + B) * Real.exp (K * u) := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hB h₁) _
    rw [Real.norm_eq_abs]
    refine (hf u hu).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ hC) hP)
      (mul_nonneg (by positivity) (paperWeight_pos k n u z).le)).trans ?_
    calc
      _ = C * (1 + ‖Y z‖) * ((D + B) * P * E u) := by unfold E; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (absorb_paper_speed C ‖Y z‖)
        (mul_nonneg (by positivity) (hE _).le)).trans_eq (by unfold G K L; ring)
  have hi : IntegrableOn G (Icc 0 t) := hG.integrableOn_Icc
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.integrable.const_mul L) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using hbound u hu
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hprim hL).trans_eq (by unfold L E K; ring)

/-- The initial phase derivatives obey the paper's weight at all nonnegative
times, with a constant independent of the kernel and amplitude. -/
theorem paper_initial_bound (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : Kernel, ∀ d : ℝ, ∀ l : List Phase, l.length = j →
      ∀ t ≥ (0 : ℝ), ∀ z,
        |InitialChain.mixed (fun w => datum k d w.1 w.2) l z| ≤
          A * |d| * (l.map norm).prod * paperWeight k j t z := by
  obtain ⟨A,hA,h⟩ := free_phase_bound_uniform j
  refine ⟨A,hA,fun k d l hl t ht z => ?_⟩
  have hi := h k d 0 ⟨le_rfl,zero_le_one⟩ l hl z
  simp only [free,backward,zero_smul,sub_zero,Prod.mk.eta] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg hA (abs_nonneg _)) (prod_nonneg l)))
  unfold paperWeight
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [ht]) (sq_nonneg _)))
    (mul_nonneg (profile_pos ..).le (pow_nonneg (radial_pos k (paperRadius_pos z)).le j))

/-- The wider radial argument is absorbed by the spare Gaussian decay,
uniformly in the kernel and in time up to focusing. -/
theorem paper_sharp (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : Kernel, ∀ t ≤ (1 : ℝ), ∀ z,
      paperWeight k j t z ≤ A * sharpWeight k j 0 (3/8) z := by
  obtain ⟨A,ha,hA⟩ := poly_exp (2 * j) (by norm_num : (0 : ℝ) < 1/8)
  refine ⟨A,ha.le,fun k t ht z => ?_⟩
  have hR : paperRadius z ≤ (1 + ‖Y z‖) * bracket z.2 := by
    unfold paperRadius
    linarith only [mul_le_mul_of_nonneg_left (bracket_one z.2) (norm_nonneg (Y z))]
  have hd : radialWidth k (paperRadius z) ≤ (1 + ‖Y z‖) ^ 2 * width k z.2 :=
    radial_scale k (by linarith only [norm_nonneg (Y z)] : 1 ≤ 1 + ‖Y z‖)
      (paperRadius_pos z) (bracket_pos z.2) hR
  have he : (1 + ‖Y z‖) ^ (2 * j) * Real.exp (-((3-t)/4) * ‖Y z‖ ^ 2) ≤
      A * Real.exp (-(3/8) * ‖Y z‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (hA _ (norm_nonneg _)) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖Y z‖)]
  have hp := profile_pos k z.2
  have hw : 0 < width k z.2 := radial_pos k (bracket_pos _)
  unfold paperWeight sharpWeight tailOrder
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radial_pos k (paperRadius_pos z)).le hd j) hp.le) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ profile k z.2 * width k z.2 ^ j)).trans_eq (by ring))
  rw [mul_pow,pow_mul]
  exact le_of_eq (by ring)

end BoltzmannBlowup.Regular
