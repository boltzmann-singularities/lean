module

public import Boltzmann.Geometry.LargeDefs
public import Boltzmann.Collision.Gain

/-!
# Uniform jump direction at a fixed angle

Section 3, Lemma 2 (`lem:geometry`), cutoff case of `eq:large`.
Swapping the two members of a uniform perpendicular frame and dilating
the radius by ρ gives `lintegral_jump_scale`. In particular, the factor
ρ³ cancels the Jacobian in `jump_tail_integral`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped Real ENNReal

/-- The full space integral can be parametrised by the jump with Jacobian ρ³. -/
theorem lintegral_jump_scale (v : Vel) {ρ : ℝ} (hρ : 0 < ρ)
    {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z) = ENNReal.ofReal (ρ ^ 3) *
      ∫⁻ z, ∫⁻ ω, F (v + jump v z ρ ω) ∂azimuth (z - v) := by
  have hf : Measurable (Function.uncurry (fun z (_ : Vel) => F z)) :=
    hF.comp measurable_fst
  have hg : Measurable (Function.uncurry (fun z ω => F (v + jump v z ρ ω))) :=
    hF.comp (show Measurable (fun a : Vel × Vel => v + jump v a.1 ρ a.2) by
      unfold jump
      fun_prop)
  have hl : (∫⁻ z, F z) = (∫⁻ z : Vel, ∫⁻ _ : Vel, F z ∂azimuth (z - v)) := by simp
  rw [hl, lintegral_partner_add v hf, lintegral_partner_add v hg,
    polar_dilate hρ (fun R => ∫⁻ b, F (v + R • b.1) ∂frameLaw), mul_left_comm]
  refine congrArg (ENNReal.ofReal (ρ ^ 3) * ·) ?_
  refine congrArg (ENNReal.ofReal (4 * π) * ·) ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hm : Measurable (fun b : Vel × Vel => F (v + (ρ * r) • b.1)) :=
    hF.comp (by fun_prop)
  rw [← preserve_frameLaw_swap.lintegral_comp hm]
  refine congrArg (ENNReal.ofReal (r ^ 2) * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_frameLaw] with b hb
  simp only [jump, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
    hb.1, mul_one, Prod.fst_swap, mul_comm ρ]


/-- Exact integral for the velocity tail in the gain, independent of the angle. -/
theorem jump_tail_integral {p ρ : ℝ} (hp : 3 < p) (hρ : 0 < ρ) (v : Vel) :
    (∫⁻ z, ∫⁻ ω, ENNReal.ofReal (ρ ^ 3 * bracket (v + jump v z ρ ω) ^ (-p))
      ∂azimuth (z - v)) = ENNReal.ofReal (tailMass p) := by
  have hF : Measurable (fun z : Vel => ENNReal.ofReal (bracket z ^ (-p))) := by
    unfold bracket
    fun_prop
  unfold tailMass
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_bracket_rpow_neg hp)
    (Eventually.of_forall fun z => Real.rpow_nonneg (bracket_pos z).le _),
    lintegral_jump_scale v hρ hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ => ENNReal.ofReal_mul (pow_nonneg hρ.le _)

end Boltzmann.Geometry
