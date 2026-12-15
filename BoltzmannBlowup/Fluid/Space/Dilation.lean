module

public import BoltzmannBlowup.Fluid.Space.Algebra
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation and the current norm

We use the exact scaling in `eq:profile` and `eq:match`. In three dimensions,
both terms of the X norm pick up a square root under parabolic rescaling.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {u v : Vel → Vel} {r : ℝ} {p : ℝ≥0∞}

/-- Lebesgue measure under multiplication by a positive scale in ℝ³. -/
theorem measurePreserving_dilate (hr : 0 < r) :
    MeasurePreserving (fun x : Vel => r • x) volume
      (ENNReal.ofReal ((r ^ 3)⁻¹) • volume) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_addHaar_smul volume hr.ne', show Module.finrank ℝ Vel = 3 by simp [Vel],
    abs_of_pos (by positivity)]

/-- Preservation of finite Lᵖ norms under spatial dilation. -/
theorem memLp_dilate {E : Type*} [NormedAddCommGroup E] {f : Vel → E}
    (hf : MemLp f p volume) (hr : 0 < r) : MemLp (fun x : Vel => f (r • x)) p volume :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (measurePreserving_dilate hr)

/-- Exact factor for the real value of a finite Lᵖ norm in dimension three. -/
theorem real_eLpNorm_dilate {E : Type*} [NormedAddCommGroup E] {f : Vel → E}
    (hf : MemLp f p volume) (hr : 0 < r) :
    (eLpNorm (fun x : Vel => f (r • x)) p volume).toReal =
      r ^ (-(3 : ℝ) / p.toReal) * (eLpNorm f p volume).toReal := by
  let c := ENNReal.ofReal ((r ^ 3)⁻¹)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (r ^ 3)⁻¹)).ne'
  have hm : MemLp f p (c • volume) := hf.smul_measure ENNReal.ofReal_ne_top
  change (eLpNorm (f ∘ (fun x : Vel => r • x)) p volume).toReal = _
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (measurePreserving_dilate hr),
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  congr 1
  simp only [c, ENNReal.toReal_ofReal (by positivity : 0 ≤ (r ^ 3)⁻¹), ENNReal.toReal_div,
    ENNReal.toReal_one]
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hr.le, neg_div, Real.rpow_neg hr.le]
  norm_num [div_eq_mul_inv]

/-- Both factors in a rescaled gradient. -/
theorem spatialDerivative_rescale (i : Fin 3) (hu : Differentiable ℝ u) (r : ℝ) :
    spatialDerivative i (rescale r u) = (r ^ 2) • (fun x => spatialDerivative i u (r • x)) := by
  funext x
  have h := ((hu (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)).const_smul r
  change fderiv ℝ (r • (u ∘ (fun z : Vel => r • z))) x (axis i) = _
  rw [h.fderiv]
  simp [spatialDerivative, sq, mul_smul]

/-- Rescaling preserves membership in X. -/
theorem MemX.rescale (hu : MemX u) (hr : 0 < r) : MemX (rescale r u) := by
  refine ⟨by have h := hu.1; unfold Fluid.rescale; fun_prop,
    (memLp_dilate hu.2.1 hr).const_smul r, fun i => ?_⟩
  rw [spatialDerivative_rescale i hu.differentiable]
  exact (memLp_dilate (hu.2.2 i) hr).const_smul (r ^ 2)

private theorem velocityScale (hr : 0 < r) :
    r * r ^ (-(3 : ℝ) / 6) = Real.sqrt r := by
  rw [Real.sqrt_eq_rpow]
  calc
    _ = r ^ (1 : ℝ) * r ^ (-(3 : ℝ) / 6) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hr]; norm_num

private theorem derivativeScale (hr : 0 < r) :
    r ^ 2 * r ^ (-(3 : ℝ) / 2) = Real.sqrt r := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hr]
  norm_num

/-- Dilation multiplies the homogeneous gradient norm by √r. -/
theorem gradNorm_rescale (hu : MemX u) (hr : 0 < r) :
    gradNorm (rescale r u) = Real.sqrt r * gradNorm u := by
  unfold gradNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spatialDerivative_rescale i hu.differentiable, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    real_eLpNorm_dilate (hu.2.2 i) hr, ENNReal.toReal_ofNat, ← mul_assoc, derivativeScale hr]

/-- Dilation multiplies the full X norm by √r. -/
theorem xNorm_rescale (hu : MemX u) (hr : 0 < r) :
    xNorm (rescale r u) = Real.sqrt r * xNorm u := by
  change (eLpNorm (r • (fun x : Vel => u (r • x))) 6 volume).toReal + gradNorm (rescale r u) =
    Real.sqrt r * ((eLpNorm u 6 volume).toReal + gradNorm u)
  rw [gradNorm_rescale hu hr, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, Real.norm_eq_abs, abs_of_pos hr, real_eLpNorm_dilate hu.2.1 hr,
    ENNReal.toReal_ofNat, ← mul_assoc, velocityScale hr, mul_add]

/-- Spatial rescaling commutes with subtraction. -/
theorem rescale_sub (r : ℝ) (u v : Vel → Vel) :
    rescale r (u - v) = rescale r u - rescale r v := by
  ext x
  simp only [rescale, Pi.sub_apply, smul_sub]

/-- Successive rescalings multiply their factors. -/
theorem rescale_rescale (r s : ℝ) (u : Vel → Vel) :
    rescale r (rescale s u) = rescale (r*s) u := by
  funext x
  simp only [rescale, smul_smul, mul_comm s r]

end BoltzmannBlowup.Fluid
