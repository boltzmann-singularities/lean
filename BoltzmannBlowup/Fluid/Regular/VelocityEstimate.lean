module

public import BoltzmannBlowup.Fluid.Regular.Gamma
public import BoltzmannBlowup.Collision.Radial

/-!
# Velocity L² control of the nonlinear growth

For continuation in §2 (`sec:regular`), a velocity L² bound on the
quotient by the square root Maxwellian suffices to make the growth of
its supremum norm at most linear. We split according to which outgoing
velocity is farther from the test velocity. On that part the radial
change of variables has an integrable kernel with bounded total mass.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Regular

private def radialCut (a : ℝ) : ℝ → ℝ≥0∞ := (Iic (2*a)).indicator (fun _ => 1)

private theorem radialCut_bound {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (2 / a) * (∫⁻ r in Ici a, radialCut a r) ≤ ENNReal.ofReal 2 := by
  unfold radialCut
  rw [setLIntegral_indicator measurableSet_Iic,Iic_inter_Ici,setLIntegral_one,
    Real.volume_Icc,show 2*a-a = a by ring,← ENNReal.ofReal_mul (by positivity)]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · rw [div_mul_cancel₀ _ ha.ne']

private def farSquare (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  if ‖v - p.1‖ ≤ 2 * ‖postW v p.1 p.2 - v‖ then f (postW v p.1 p.2) ^ 2 else 0

private theorem farSquare_nonneg (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    0 ≤ farSquare f v p := by
  unfold farSquare
  split <;> positivity

private theorem farSquare_bound {f : Vel → ℝ} (hf : Continuous f)
    (hi : Integrable (fun u => f u ^ 2)) (v : Vel) :
    Integrable (farSquare f v) collisionMeasure ∧
      (∫ p, farSquare f v p ∂collisionMeasure) ≤ 2 * ∫ u, f u ^ 2 := by
  let G := fun u => ENNReal.ofReal (f u ^ 2)
  have hg : Measurable G := by unfold G; fun_prop
  have hr : Measurable (Function.uncurry radialCut) := by
    unfold Function.uncurry radialCut
    simp only [Set.indicator,mem_Iic]
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      measurable_const measurable_const
  have hlin : (∫⁻ p, ENNReal.ofReal (farSquare f v p) ∂collisionMeasure) ≤
      ENNReal.ofReal (2 * ∫ u, f u ^ 2) := by
    calc
      _ = ∫⁻ p, G (postW v p.1 p.2) * radialCut ‖postW v p.1 p.2 - v‖ ‖v - p.1‖
          ∂collisionMeasure := by
        refine lintegral_congr (fun p => ?_)
        simp only [farSquare,G,radialCut,Set.indicator,mem_Iic]
        split <;> simp
      _ ≤ ∫⁻ u, G u * ENNReal.ofReal 2 := by
        rw [lintegral_postW_radial v hg hr]
        exact lintegral_mono (fun u => mul_le_mul_right (radialCut_bound (norm_nonneg _)) _)
      _ = _ := by
        rw [lintegral_mul_const _ hg,mul_comm,ENNReal.ofReal_mul (by norm_num),
          ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  have hm : Measurable (farSquare f v) := by
    unfold farSquare postW
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (by fun_prop) measurable_const
  have hn : 0 ≤ᵐ[collisionMeasure] farSquare f v :=
    Eventually.of_forall (farSquare_nonneg f v)
  have hi' : Integrable (farSquare f v) collisionMeasure :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn] at hlin
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _))).mp hlin⟩

private def reverseAngle (p : CollisionSpace) : CollisionSpace := (p.1,-p.2)

private theorem reverseAngle_preserving :
    MeasurePreserving reverseAngle collisionMeasure collisionMeasure :=
  (MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg

private theorem reverseAngle_embedding : MeasurableEmbedding reverseAngle :=
  MeasurableEmbedding.id.prodMap measurableEmbedding_neg

private theorem farSquare_reverse (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    farSquare f v (reverseAngle p) =
      if ‖v - p.1‖ ≤ 2 * ‖postV v p.1 p.2 - v‖ then f (postV v p.1 p.2) ^ 2 else 0 := by
  simp only [farSquare,reverseAngle,postW,postV,coe_neg_sphere,smul_neg,sub_neg_eq_add]
  rfl

private theorem square_majorant {a B : ℝ} (ha : |a| ≤ B) (b : ℝ) (w : Vel) :
    |sqrtM w * (a * b)| ≤ B * (M w + b ^ 2) := by
  have h : sqrtM w * |b| ≤ M w + b ^ 2 := by
    nlinarith only [sq_nonneg (sqrtM w - |b|),sq_abs b,sqrtM_sq w,sq_nonneg b,(M_pos w).le]
  rw [abs_mul,abs_of_pos (sqrtM_pos _),abs_mul,mul_left_comm]
  exact mul_le_mul ha h (mul_nonneg (sqrtM_pos _).le (abs_nonneg _)) ((abs_nonneg _).trans ha)

private theorem gamma_square_majorant {f : Vel → ℝ} {B : ℝ} (hf : ∀ v, |f v| ≤ B)
    (v : Vel) (p : CollisionSpace) :
    |gammaTerm f f v p| ≤ B * ((M p.1 + M p.1 + f p.1 ^ 2) +
      farSquare f v p + farSquare f v (reverseAngle p)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf v)
  have hq : |sqrtM p.1 * QplusTerm f f v p| ≤ B * (M p.1 +
      farSquare f v p + farSquare f v (reverseAngle p)) := by
    by_cases hw : ‖v - p.1‖ ≤ 2 * ‖postW v p.1 p.2 - v‖
    · refine (square_majorant (hf (postV v p.1 p.2)) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ hB)
      rw [show farSquare f v p = _ from ite_eq_left hw]
      exact le_add_of_nonneg_right (farSquare_nonneg ..)
    · have hv : ‖v - p.1‖ ≤ 2 * ‖postV v p.1 p.2 - v‖ := by
        have h := norm_sub_le (postV v p.1 p.2.val - v) (postW v p.1 p.2.val - v)
        rw [sub_sub_sub_cancel_right,collision_relative,norm_smul,
          Real.norm_of_nonneg (norm_nonneg _),
          show ‖p.2.val‖ = 1 by simpa only [Metric.mem_sphere,dist_zero_right] using p.2.property,
          mul_one] at h
        linarith
      rw [QplusTerm,mul_comm (f (postV ..)),farSquare_reverse,ite_eq_left hv]
      refine (square_majorant (hf _) _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
      exact add_le_add_left (le_add_of_nonneg_right (farSquare_nonneg ..)) _
  rw [gammaTerm_self,mul_sub]
  exact (abs_sub _ _).trans ((add_le_add hq (square_majorant (hf v) (f p.1) p.1)).trans_eq
    (by ring))

/-- Growth is at most linear in the supremum of a bounded velocity slice
when its velocity L² norm stays bounded. -/
theorem gamma_self_linear {f : Vel → ℝ} {B : ℝ} (hc : Continuous f)
    (hf : ∀ v, |f v| ≤ B) (hi : Integrable (fun u => f u ^ 2)) (v : Vel) :
    |Γ f f v| ≤ B * (2 + 5 * ∫ u, f u ^ 2) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf v)
  have hm : Integrable (fun p : CollisionSpace => M p.1) collisionMeasure :=
    integrable_M.comp_fst scattering
  have hs : Integrable (fun p : CollisionSpace => f p.1 ^ 2) collisionMeasure :=
    hi.comp_fst scattering
  have he (g : Vel → ℝ) :
      (∫ p : CollisionSpace, g p.1 ∂collisionMeasure) = ∫ u, g u := by
    change (∫ p : CollisionSpace, g p.1 ∂volume.prod scattering) = _
    rw [integral_fun_fst,probReal_univ,one_smul]
  obtain ⟨h₁,h₂⟩ := farSquare_bound hc hi v
  have h₃ := (reverseAngle_preserving.integrable_comp h₁.aestronglyMeasurable).mpr h₁
  rw [Γ,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((((hm.add hm).add hs).add h₁).add h₃).const_mul B) ?_).trans ?_
  · exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact gamma_square_majorant hf v p
  · rw [integral_const_mul, integral_add' (((hm.add hm).add hs).add h₁) h₃,
      integral_add' ((hm.add hm).add hs) h₁,integral_add' (hm.add hm) hs,integral_add' hm hm,
      he M, integral_M,he (fun u => f u ^ 2)]
    have h₄ : (∫ p, (farSquare f v ∘ reverseAngle) p ∂collisionMeasure) =
        ∫ p, farSquare f v p ∂collisionMeasure :=
      reverseAngle_preserving.integral_comp reverseAngle_embedding _
    rw [h₄]
    apply mul_le_mul_of_nonneg_left _ hB
    linarith only [h₂]

end BoltzmannBlowup.Fluid.Regular
