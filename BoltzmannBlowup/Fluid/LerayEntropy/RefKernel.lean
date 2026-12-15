module

public import BoltzmannBlowup.Fluid.LerayEntropy.Cosine

/-!
# Equivalence with the reflection-normal collision kernel

The kernel in Remark 4 of `sec:conclude` integrates against surface
area in the normal variable. Summing the two hemispheres and dividing
by the area of the sphere gives the factor 1/(2π).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

/-- Reflection kernel against unnormalized area for a fixed incoming unit axis. -/
def kernel (e w : Vel) := |⟪e,w⟫| / (2 * π)

/-- Surface measure weighted by the reflection kernel. -/
def normals (e : Vel) :=
  (volume : Measure Vel).toSphere.withDensity (fun ω => ENNReal.ofReal (kernel e ω.val))

variable {e : Vel} {H : Vel → ℝ≥0∞}

private theorem antipodal (e v : Vel) (H : Vel → ℝ≥0∞) :
    incoming e H v + incoming e H (-v) =
      2 * (ENNReal.ofReal (2 * |⟪e,v⟫|) * H (reflect e v)) := by
  rw [incoming,incoming,reflect_neg,inner_neg_right,← add_mul,← mul_assoc]
  congr 1
  rw [two_mul,← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * |⟪e,v⟫|) (by positivity)]
  rcases le_total 0 ⟪e,v⟫ with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -4 * ⟪e,v⟫ ≤ 0),zero_add,abs_of_nonneg h]
    ring_nf
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -4 * -⟪e,v⟫ ≤ 0),add_zero,abs_of_nonpos h]
    ring_nf

private theorem both_sides (he : ‖e‖ = 1) (hH : Measurable H) :
    (∫⁻ σ, ENNReal.ofReal (2 * |⟪e,σ.val⟫|) * H (reflect e σ.val) ∂scattering) =
      ∫⁻ σ, H σ.val ∂scattering := by
  have hm : Measurable (fun ω : sphere (0:Vel) 1 => incoming e H ω.val) :=
    (incoming_meas e hH).comp measurable_subtype_coe
  apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness)).mp
  rw [← lintegral_const_mul' _ _ (by finiteness),two_mul]
  simp_rw [← antipodal]
  rw [lintegral_add_left hm]
  have ht := measurePreserving_scattering_neg.lintegral_comp hm
  simp only [coe_neg_sphere] at ht
  rw [ht,incoming_integral he hH]

private theorem scale (e w : Vel) :
    ENNReal.ofReal (2 * |⟪e,w⟫|) = ENNReal.ofReal (4*π) * ENNReal.ofReal (kernel e w) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*π), kernel]
  congr 1
  field_simp
  ring

/-- The reflection kernel yields the isotropic scattering law for every
nonnegative measurable test of the outgoing relative direction. -/
theorem lintegral_reflect (he : ‖e‖ = 1) (hH : Measurable H) :
    (∫⁻ ω, H (reflect e ω.val) ∂normals e) =
      ∫⁻ σ, H σ.val ∂scattering := by
  have hw : Measurable (fun ω : sphere (0:Vel) 1 => ENNReal.ofReal (kernel e ω.val)) := by
    unfold kernel
    fun_prop
  have hi : Measurable (fun ω : sphere (0:Vel) 1 => H (reflect e ω.val)) := by
    unfold reflect
    fun_prop
  rw [normals,lintegral_withDensity_eq_lintegral_mul _ hw hi,← both_sides he hH,
    scattering,lintegral_smul_measure,smul_eq_mul]
  simp_rw [scale,mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,one_mul]
  rfl

/-- The weighted normal law has unit mass. -/
theorem normals_probability (he : ‖e‖ = 1) : IsProbabilityMeasure (normals e) := by
  constructor
  simpa only [lintegral_one,measure_univ] using
    lintegral_reflect he (H := fun _ => 1) measurable_const

/-- Equality of the two pushforward measures on outgoing directions. -/
theorem outgoing_law (he : ‖e‖ = 1) :
    (normals e).map (fun ω => reflect e ω.val) =
      scattering.map (fun σ => σ.val) := by
  have hr : Measurable (fun ω : sphere (0:Vel) 1 => reflect e ω.val) := by
    unfold reflect
    fun_prop
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  rw [lintegral_map hH hr,lintegral_map hH measurable_subtype_coe]
  exact lintegral_reflect he hH

/-- Real-valued angular averages agree in the two parametrizations. -/
theorem integral_reflect (he : ‖e‖ = 1) {f : Vel → ℝ} (hf : Measurable f) :
    (∫ ω, f (reflect e ω.val) ∂normals e) = ∫ σ, f σ.val ∂scattering := by
  have hr : Measurable (fun ω : sphere (0:Vel) 1 => reflect e ω.val) := by
    unfold reflect
    fun_prop
  rw [← integral_map_of_stronglyMeasurable hr hf.stronglyMeasurable,
    outgoing_law he,integral_map_of_stronglyMeasurable measurable_subtype_coe
      hf.stronglyMeasurable]

end BoltzmannBlowup.Fluid.Reflection
