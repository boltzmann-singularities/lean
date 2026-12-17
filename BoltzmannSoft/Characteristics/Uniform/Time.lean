module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

/-!
# Time integration on a characteristic

The projection and integration in `eq:line` (2.1), §2.1, hold in any
real inner product space. Theorem `gaussian_line_decay` distinguishes
the two ranges using a threshold γ₀ for γ. The dimension enters only
through γ₀, which is −2 in §2.1 and −1 in Remark 4 (Dimension two).
The Fubini argument `line_integral_transfer_on` and exhaustion
`line_integral_Ici_of_Icc` are adapted from the focusing branch of
boltzmann-singularities/lean.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace BoltzmannSoft.Uniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projecting onto the line gives a scalar Gaussian centred at the
time of closest approach to the origin. -/
theorem line_projection (Y u : E) (hu : u ≠ 0) (s : ℝ) :
    ‖u‖ ^ 2 * (s - (1 + inner ℝ Y u / ‖u‖ ^ 2)) ^ 2 ≤ ‖Y + (1 - s) • u‖ ^ 2 := by
  have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  let a := 1 + inner ℝ Y u / ‖u‖ ^ 2
  have he : inner ℝ (Y + (1 - s) • u) u = (a - s) * ‖u‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    unfold a
    rw [sub_mul (1 + inner ℝ Y u / ‖u‖ ^ 2) s, add_mul, div_mul_cancel₀ _ hp.ne']
    ring
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    ‖u‖ ^ 2 * (s - a) ^ 2 * ‖u‖ ^ 2 = (inner ℝ (Y + (1 - s) • u) u) ^ 2 := by
      rw [he]
      ring
    _ ≤ (‖Y + (1 - s) • u‖ * ‖u‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖Y + (1 - s) • u‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _

/-- The time integral of the partner Gaussian on `[0,T]` in `eq:line`.
Only nonzero relative velocity is required. -/
theorem gaussian_line_bound_on (T : ℝ) (Y u : E) (hu : u ≠ 0) :
    (∫ s : ℝ in Set.Icc 0 T, Real.exp (-(‖Y + (1 - s) • u‖ ^ 2))) ≤
      Real.sqrt Real.pi / ‖u‖ := by
  let a := 1 + inner ℝ Y u / ‖u‖ ^ 2
  let g := fun s : ℝ => Real.exp (-(‖u‖ ^ 2) * s ^ 2)
  have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hg : Integrable (fun s : ℝ => g (s - a)) :=
    (integrable_exp_neg_mul_sq hp).comp_sub_right a
  calc
    _ ≤ ∫ s : ℝ in Set.Icc 0 T, g (s - a) := by
      refine setIntegral_mono_of_nonneg (fun _ _ => (Real.exp_pos _).le) ?_ hg.integrableOn
      intro s _
      unfold g
      rw [Real.exp_le_exp, neg_mul]
      exact neg_le_neg (line_projection Y u hu s)
    _ ≤ ∫ s : ℝ, g (s - a) :=
      setIntegral_le_integral hg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    _ = ∫ s : ℝ, g s := integral_sub_right_eq_self g a
    _ = Real.sqrt (Real.pi / ‖u‖ ^ 2) := integral_gaussian (‖u‖ ^ 2)
    _ = Real.sqrt Real.pi / ‖u‖ := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (norm_nonneg _)]

/-- Gain of a power κ from the Gaussian. Above the threshold γ₀, the
full power one is available with no dependence on the time horizon. -/
theorem gaussian_line_decay {T L γ₀ γ κ : ℝ} (ht : 0 ≤ L) (hT : γ₀ < γ ∨ T ≤ L)
    (hκ : 0 < κ) (hu : κ < 1) (Y u : E) (hne : u ≠ 0) :
    (∫ s : ℝ in Icc 0 T, Real.exp (-‖Y + (1 - s) • u‖ ^ 2)) ≤
      (if γ₀ < γ then Real.sqrt Real.pi else L + Real.sqrt Real.pi) *
        ‖u‖ ^ (-(if γ₀ < γ then 1 else κ)) := by
  have hg := gaussian_line_bound_on T Y u hne
  have hr := norm_pos_iff.mpr hne
  by_cases h : γ₀ < γ
  · rw [ite_eq_left h, ite_eq_left h, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact hg
  rw [ite_eq_right h, ite_eq_right h]
  rcases le_total 1 ‖u‖ with h₁ | h₁
  · have hp := Real.rpow_le_rpow_of_exponent_le h₁ (neg_le_neg hu.le)
    rw [Real.rpow_neg_one] at hp
    rw [div_eq_mul_inv] at hg
    exact hg.trans (mul_le_mul (le_add_of_nonneg_left ht) hp (inv_nonneg.mpr hr.le)
      (by positivity))
  · have hp : 1 ≤ ‖u‖ ^ (-κ) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hr h₁ (neg_nonpos.mpr hκ.le)
    calc
      _ ≤ ∫ _s : ℝ in Icc 0 T, (1 : ℝ) := by
        refine setIntegral_mono_of_nonneg (fun _ _ => (Real.exp_pos _).le) ?_
          (integrableOn_const measure_Icc_lt_top.ne)
        exact fun _ _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      _ ≤ L := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, sub_zero]
        exact max_le (hT.resolve_left h) ht
      _ ≤ _ := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) hp)

/-- Change the order of integration in the characteristic estimate.
The time fibres are continuous and have a common integrable majorant
after time integration. -/
theorem line_integral_transfer_on (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {F : Ω × ℝ → ℝ} {B : Ω → ℝ} (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) (hc : ∀ w : Ω, Continuous (fun s : ℝ => F (w, s)))
    (hi : Integrable B μ)
    (hb : ∀ᵐ w ∂μ, (∫ s in Icc (0 : ℝ) T, F (w, s)) ≤ B w) :
    Integrable F (μ.prod (volume.restrict (Icc 0 T))) ∧
    IntegrableOn (fun s => ∫ w, F (w, s) ∂μ) (Icc 0 T) ∧
    (∫ s in Icc (0 : ℝ) T, ∫ w, F (w, s) ∂μ) ≤ ∫ w, B w ∂μ := by
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have hm' : AEStronglyMeasurable F (μ.prod ν) := hm.aestronglyMeasurable
  have hI : Integrable (fun w => ∫ s, F (w, s) ∂ν) μ := by
    refine hi.mono' hm'.integral_prod_right' ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun s => hn (w, s)))]
    exact hw
  have hprod : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hm').mpr ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · exact (hc w).integrableOn_Icc
    · have hab (z : Ω × ℝ) : ‖F z‖ = F z := by rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
      simpa only [hab] using hI
  refine ⟨hprod, hprod.integral_prod_right, ?_⟩
  rw [← integral_prod_symm F hprod, integral_prod F hprod]
  exact integral_mono_ae hI hi hb

/-- A uniform bound on compact time intervals passes to the entire
forward half-line for nonnegative integrands. -/
theorem line_integral_Ici_of_Icc {F : ℝ → ℝ} {C : ℝ}
    (hn : ∀ s, 0 ≤ F s)
    (h : ∀ T : ℝ, 0 ≤ T → IntegrableOn F (Icc 0 T) ∧ (∫ s in Icc 0 T, F s) ≤ C) :
    IntegrableOn F (Ici 0) ∧ (∫ s in Ici 0, F s) ≤ C := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hc : AECover μ atTop (fun n : ℕ => Iic (n : ℝ)) :=
    aecover_Iic tendsto_natCast_atTop_atTop
  have hfin (n : ℕ) : IntegrableOn F (Iic (n : ℝ)) μ ∧
      (∫ s in Iic (n : ℝ), F s ∂μ) ≤ C := by
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
    exact h n (Nat.cast_nonneg _)
  have hb := Eventually.of_forall (f := atTop) fun n => (hfin n).2
  have hi := hc.integrable_of_integral_bounded_of_nonneg_ae C
    (fun n => (hfin n).1) (ae_of_all _ hn) hb
  exact ⟨hi, le_of_tendsto (hc.integral_tendsto_of_countably_generated hi) hb⟩

end BoltzmannSoft.Uniform
