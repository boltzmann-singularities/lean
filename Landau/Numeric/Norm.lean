module

public import Landau.Numeric.Radial
public import Landau.Data.Sobolev

/-!
# A numerical bound for the common Sobolev majorant

Section 1.2, (1.2) (`eq:data`). Integration in y gives the exact
volume factor D⁻³. Combining this with the two numerical radial bounds
controls the L² norm of P D² independently of the amplitude.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped ContDiff

namespace Landau.Numeric

/-- The exact velocity Jacobian for the spatially scaled localisation. -/
theorem integral_scaled_Phi {F : Vel → ℝ} (hm : Measurable F) (hn : ∀ v, 0 ≤ F v)
    (hi : Integrable (fun v => F v * D (bracket v) ^ (-3 : ℤ))) :
    (∫ q : Phase, F q.2 * Phi (D (bracket q.2) • q.1) ∂volume.prod volume) =
      (∫ v, F v * D (bracket v) ^ (-3 : ℤ)) * ∫ y, Phi y := by
  rw [integral_prod_symm _ (integrable_scaled_Phi hm hn hi), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have hd := D_pos (bracket_pos v)
  dsimp only
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume Phi _ (hR := hd.le),
    show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
    show D (bracket v) ^ (-3 : ℤ) = (D (bracket v) ^ 3)⁻¹ by norm_num, mul_assoc]

/-- An explicit bound for the phase integral by the radial factor. -/
theorem integral_scaled_Phi_le {F : Vel → ℝ} (hm : Measurable F) (hn : ∀ v, 0 ≤ F v)
    (hi : Integrable (fun v => F v * D (bracket v) ^ (-3 : ℤ))) {A : ℝ} (hA : 0 ≤ A)
    (hb : (∫ v, F v * D (bracket v) ^ (-3 : ℤ)) ≤ A) :
    (∫ q : Phase, F q.2 * Phi (D (bracket q.2) • q.1) ∂volume.prod volume) ≤ A * 6 := by
  rw [integral_scaled_Phi hm hn hi]
  exact mul_le_mul hb integral_Phi_le (integral_nonneg fun y => (Phi_pos y).le) hA

/-- The L² norm of the unit-amplitude order-two majorant is at most 40. -/
theorem PD2norm_le : PD2norm ≤ 40 := by
  let F := fun v : Vel => (B (bracket v) * D (bracket v) ^ 2) ^ 2
  have hm : Measurable F := by unfold F B D L bracket; fun_prop
  have hn (v : Vel) : 0 ≤ F v := sq_nonneg _
  have he : (fun v => F v * D (bracket v) ^ (-3 : ℤ)) =
      (fun v => B (bracket v) ^ 2 * D (bracket v)) := by
    funext v
    have hd := D_pos (bracket_pos v)
    rw [show D (bracket v) ^ (-3 : ℤ) = (D (bracket v) ^ 3)⁻¹ by norm_num]
    unfold F
    field_simp
  have hi : Integrable (fun v => F v * D (bracket v) ^ (-3 : ℤ)) := by
    rw [he]
    exact integrable_sobolev_weight
  have hb : (∫ v, F v * D (bracket v) ^ (-3 : ℤ)) ≤ 256 := by
    rw [he]
    exact integral_sobolev_weight_le
  rw [PD2norm, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hp : Integrable (fun z : Phase => (P z.1 z.2 * D (bracket z.2) ^ 2) ^ 2)
      (volume.prod volume) := by simpa only [zero_smul, add_zero] using integrable_sq_PD2 0
  exact (integral_mono hp (integrable_scaled_Phi hm hn hi) (fun q => sq_PD2_le q.1 q.2)).trans
    ((integral_scaled_Phi_le hm hn hi (by norm_num) hb).trans (by norm_num))

/-- The initial shear costs at most four on all derivatives through order
two. The radial L² factor then costs at most another forty. -/
theorem smallDatum_of_bound {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ {n : ℕ}, n ≤ 2 → ∀ q : Phase,
      ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) q‖ ≤
        A * P q.1 q.2 * D (bracket q.2) ^ n)
    (ε : ℝ) (hε : 0 < ε) : SmallDatum ε (160 * A) := by
  refine ⟨fun x v => datum_pos hε x v, datum_analytic ε, (datum_analytic ε).contDiff,
    fun n hn => ?_⟩
  have hh (z : Phase) :
      ‖iteratedFDeriv ℝ n (fun p : Phase => datum ε p.1 p.2) z‖ ≤
        4 * A * ε * (P (z.1 + (1 : ℝ) • z.2) z.2 * D (bracket z.2) ^ 2) := by
    have hs := norm_iteratedFDeriv_shear_le (P_contDiff.of_le (m := (n : ℕ∞ω)) (by simp)) ε 1 z
    simp only [shearCLM_apply, one_smul, abs_of_pos hε, abs_one, one_add_one_eq_two] at hs
    rw [one_smul]
    refine hs.trans ?_
    have hD := one_le_D (one_le_bracket z.2)
    have hp := P_pos (z.1 + z.2) z.2
    have hd : ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) (z.1 + z.2, z.2)‖ ≤
        A * P (z.1 + z.2) z.2 * D (bracket z.2) ^ 2 :=
      (h hn (z.1 + z.2, z.2)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hn) (mul_nonneg ha hp.le))
    have ht : (2 : ℝ) ^ n ≤ 4 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hd ht (by positivity) (by positivity)) hε.le).trans_eq (by ring)
  obtain ⟨hb, hi, hl⟩ := derivative_bounds_of_PD2 (datum_analytic ε).contDiff
    (by positivity : 0 ≤ 4 * A * ε) hh
  refine ⟨fun z => (hb z).trans ?_, hi, hl.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ha) hε.le
  · exact (mul_le_mul_of_nonneg_left PD2norm_le (by positivity)).trans_eq (by ring)

end Landau.Numeric
