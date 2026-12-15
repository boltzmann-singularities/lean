module

public import BoltzmannBlowup.Fluid.LerayEntropy.Latitude

/-!
# The axial Jacobian of the reflection law

For Remark 4 of `sec:conclude`, restrict the reflection normal to the
hemisphere opposite the incoming direction. If t is its axial cosine,
the outgoing cosine is 1 − 2t². Its derivative gives the full angular
factor on this hemisphere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

/-- Reflection of the incoming direction in the plane normal to ω. -/
def reflect (e ω : Vel) := e - (2 * ⟪e,ω⟫) • ω

/-- The direction is unchanged by reversing the chosen normal. -/
theorem reflect_neg (e ω : Vel) : reflect e (-ω) = reflect e ω := by
  rw [reflect,reflect,inner_neg_right,mul_neg,neg_smul,smul_neg,neg_neg]

/-- Reflection preserves length for unit normals. -/
theorem reflect_norm (e : Vel) (ω : sphere (0:Vel) 1) : ‖reflect e ω.val‖ = ‖e‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hw : ‖ω.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using ω.property
  rw [reflect,norm_sub_sq_real,real_inner_smul_right,norm_smul,hw,mul_one,Real.norm_eq_abs,sq_abs]
  ring

private def turn (t : ℝ) := 1 - 2*t^2

private theorem image : turn '' Ioo (-1:ℝ) 0 = Ioo (-1:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨t,⟨hl,hu⟩,rfl⟩
    unfold turn
    exact ⟨by nlinarith,by nlinarith⟩
  · rintro ⟨hl,hu⟩
    have hp : 0 < (1-y)/2 := by linarith
    refine ⟨-Real.sqrt ((1-y)/2),⟨?_,neg_neg_of_pos (Real.sqrt_pos.mpr hp)⟩,?_⟩
    · rw [neg_lt_neg_iff]
      exact (Real.sqrt_lt hp.le (by norm_num)).mpr (by linarith)
    rw [turn,neg_sq,Real.sq_sqrt hp.le]
    ring

private theorem derivative (t : ℝ) (_ht : t ∈ Ioo (-1:ℝ) 0) :
    HasDerivWithinAt turn (-4*t) (Ioo (-1) 0) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul 2).const_sub 1
  convert h.hasDerivWithinAt (s := Ioo (-1) 0) using 1
  · rfl
  · norm_num
    ring

private theorem cosine (g : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioo (-1:ℝ) 1, g y) =
      ∫⁻ t in Ioo (-1:ℝ) 0, ENNReal.ofReal (-4*t) * g (turn t) := by
  have hi : InjOn turn (Ioo (-1:ℝ) 0) := by
    intro t ht s hs he
    unfold turn at he
    nlinarith [ht.2,hs.2]
  rw [← image,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun t => -4*t) derivative hi g]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ -4*t)]

variable {e : Vel} {t : ℝ} {H : Vel → ℝ≥0∞}

/-- Projection onto the fixed axis gives the latitude coordinate. -/
theorem axial (he : ‖e‖ = 1) (t : ℝ) (ω : Circle e) :
    ⟪e,latitude e t ω⟫ = t := by
  have ho : ⟪e,(ω.val : Vel)⟫ = 0 :=
    inner_right_of_mem_orthogonal (mem_span_singleton_self _) ω.val.property
  rw [latitude,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    he,one_pow,mul_one,real_inner_smul_right,ho,mul_zero,add_zero]

private theorem reflected (he : ‖e‖ = 1) (ht : t ∈ Ioo (-1:ℝ) 0) (ω : Circle e) :
    reflect e (latitude e t ω) = latitude e (turn t) ω := by
  have hp : 0 ≤ 1 - t^2 := by nlinarith [ht.1,ht.2]
  have hq : 0 ≤ -2*t*Real.sqrt (1-t^2) :=
    mul_nonneg (by linarith [ht.2]) (Real.sqrt_nonneg _)
  have heq : 1 - turn t ^ 2 = (-2*t*Real.sqrt (1-t^2))^2 := by
    rw [mul_pow,Real.sq_sqrt hp,turn]
    ring
  rw [reflect,axial he,latitude,latitude,heq,Real.sqrt_sq hq,turn]
  module

/-- The reflection integral with normals restricted by the negative part of the cosine. -/
def incoming (e : Vel) (H : Vel → ℝ≥0∞) (v : Vel) :=
  ENNReal.ofReal (-4 * ⟪e,v⟫) * H (reflect e v)

/-- Measurability of the weighted test. -/
theorem incoming_meas (e : Vel) (hH : Measurable H) : Measurable (incoming e H) := by
  unfold incoming reflect
  fun_prop

private theorem incoming_latitude (he : ‖e‖ = 1) (H : Vel → ℝ≥0∞)
    (ht : t ∈ Ioo (-1:ℝ) 1) :
    (∫⁻ ω, incoming e H (latitude e t ω) ∂circleArea e) =
    (Iio (0:ℝ)).indicator
      (fun s => ENNReal.ofReal (-4*s) *
        ∫⁻ ω, H (latitude e (turn s) ω) ∂circleArea e) t := by
  by_cases h : t < 0
  · rw [indicator_of_mem (mem_Iio.mpr h)]
    simp only [incoming,axial he,reflected he (show t ∈ Ioo (-1:ℝ) 0 from ⟨ht.1,h⟩)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem (show t ∉ Iio (0:ℝ) from h)]
    simp only [incoming,axial he,ENNReal.ofReal_of_nonpos
      (show -4*t ≤ 0 by linarith),zero_mul,lintegral_zero]

/-- With one choice of normal per reflection, the axial Jacobian produces
exactly the uniform outgoing law. -/
theorem incoming_integral (he : ‖e‖ = 1) (hH : Measurable H) :
    (∫⁻ σ, incoming e H σ.val ∂scattering) = ∫⁻ σ, H σ.val ∂scattering := by
  apply (ENNReal.mul_right_inj (circle_pos he).ne' (measure_ne_top _ _)).mp
  rw [scattering_latitude he (incoming_meas e hH),scattering_latitude he hH,
    setLIntegral_congr_fun measurableSet_Ioo (fun _ ht => incoming_latitude he H ht),
    setLIntegral_indicator measurableSet_Iio,inter_comm,Ioo_inter_Iio,
    min_eq_right zero_le_one,cosine (fun s => ∫⁻ ω, H (latitude e s ω) ∂circleArea e)]

end BoltzmannBlowup.Fluid.Reflection
