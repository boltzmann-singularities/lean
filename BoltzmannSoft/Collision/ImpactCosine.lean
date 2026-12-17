module

public import BoltzmannSoft.Angular.Projection
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Jacobian in the impact direction

Reference `eq:be` (1.1) and §1.3. The cosine u of the impact direction
and the scattering cosine c satisfy c = 1 − 2u². The two signs of u
give equal contributions. In `lintegral_impact_cosine` the resulting
density relative to the uniform impact direction is 2|u|.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- The outgoing cosine when u is the cosine between the incoming
relative velocity and the impact direction. -/
def impactCosine (u : ℝ) : ℝ := 1 - 2 * u^2

private theorem impact_branch {a b : ℝ} (hi : InjOn impactCosine (Ioo a b))
    (he : impactCosine '' Ioo a b = Ioo (-1) 1) (F : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo a b, ENNReal.ofReal (2 * |u|) * F (impactCosine u)) =
      ENNReal.ofReal (1/2) * ∫⁻ c in Ioo (-1) 1, F c := by
  have hd (u : ℝ) (_ : u ∈ Ioo a b) :
      HasDerivWithinAt impactCosine (-4*u) (Ioo a b) u := by
    unfold impactCosine
    convert ((((hasDerivAt_id' u).pow 2).const_mul 2).const_sub 1).hasDerivWithinAt using 1
    norm_num
    ring
  rw [← he,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  congr 2
  ring

/-- The substitution c = 1 − 2u², including its two inverse branches. -/
theorem impact_cosine_substitution (F : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (-1) 1, ENNReal.ofReal (2 * |u|) * F (impactCosine u)) =
      ∫⁻ c in Ioo (-1) 1, F c := by
  have h₀ : Continuous impactCosine := by unfold impactCosine; fun_prop
  have hm : StrictMonoOn impactCosine (Icc (-1) 0) := by
    intro a _ b hb hab
    unfold impactCosine
    nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < -a-b by linarith only [hab,hb.2])]
  have ha : StrictAntiOn impactCosine (Icc 0 1) := by
    intro a ha b _ hab
    unfold impactCosine
    nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < a+b by linarith only [ha.1,hab])]
  have h₁ : impactCosine '' Ioo (-1) 0 = Ioo (-1) 1 := by
    rw [h₀.continuousOn.image_Ioo_of_strictMonoOn (by norm_num) hm]
    norm_num [impactCosine]
  have h₂ : impactCosine '' Ioo 0 1 = Ioo (-1) 1 := by
    rw [h₀.continuousOn.image_Ioo_of_strictAntiOn (by norm_num) ha]
    norm_num [impactCosine]
  have hd : Disjoint (Ioc (-1:ℝ) 0) (Ioo 0 1) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  conv_lhs =>
    rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (-1:ℝ) ≤ 0) zero_lt_one,
      lintegral_union measurableSet_Ioo hd,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      impact_branch (hm.injOn.mono Ioo_subset_Icc_self) h₁ F,
      impact_branch (ha.injOn.mono Ioo_subset_Icc_self) h₂ F]
  rw [← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num),add_halves,ENNReal.ofReal_one,
    one_mul]

/-- The impact direction weighted by twice the absolute incoming
cosine produces the same cosine law as the scattering direction. -/
theorem lintegral_impact_cosine {e : Vel} (he : ‖e‖ = 1)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (2 * |⟪e,ω.val⟫|) * F (impactCosine ⟪e,ω.val⟫) ∂scattering) =
      ∫⁻ σ, F ⟪e,σ.val⟫ ∂scattering := by
  have hm : Measurable (fun c => ENNReal.ofReal (2 * |c|) * F (impactCosine c)) := by
    unfold impactCosine
    fun_prop
  rw [lintegral_scattering_inner he hm,impact_cosine_substitution,lintegral_scattering_inner he hF]

end BoltzmannSoft
