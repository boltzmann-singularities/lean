module

public import BoltzmannBlowup.Fluid.Advection.Kernel

/-!
# Gaussian integration by parts for spatial derivatives

For §2 (`sec:regular`), `mean_parts` moves a spatial derivative
onto the Gaussian. `heat_gradient` bounds the differentiated heat
propagator by an integrable inverse-square-root singularity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {f : Vel → ℝ} {t B : ℝ}

/-- The absolute first moment controlling the heat gradient. -/
def firstMoment := ∫ y : Vel, ‖y‖ * M y

/-- Positivity of the integrand in the first moment. -/
theorem firstMoment_nonneg : 0 ≤ firstMoment :=
  integral_nonneg fun y => mul_nonneg (norm_nonneg y) (M_pos y).le

/-- Absolute integrability of the first moment. -/
theorem firstMoment_integrable : Integrable (fun y : Vel => ‖y‖ * M y) := by
  simpa using integrable_norm_pow_mul_M 1

/-- A pointwise majorant for a once-differentiated Gaussian kernel. -/
theorem coord_bound (hb : ∀ z, |f z| ≤ B) (x y : Vel) (i : Idx) :
    ‖f x * y i * M y‖ ≤ B * (‖y‖ * M y) := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (M_pos y),← mul_assoc]
  have hb' : 0 ≤ B := (abs_nonneg _).trans (hb x)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hb x) (PiLp.norm_apply_le y i) (abs_nonneg _) hb') (M_pos y).le

/-- Integrability of a Gaussian derivative against translated bounded data. -/
theorem coord_integrable (hf : Slice f) (x : Vel) (a : ℝ) (i : Idx) :
    Integrable (fun y : Vel => f (x + a • y) * y i * M y) := by
  obtain ⟨B,_,hb⟩ := hf.value
  have hc : Continuous (fun y : Vel => f (x + a • y) * y i * M y) := by
    have := hf.smooth.continuous
    have := continuous_M
    fun_prop
  exact (firstMoment_integrable.const_mul B).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun y => coord_bound hb _ y i)

/-- Gaussian integration by parts under the affine change of variables. -/
theorem mean_parts (hf : Slice f) (x : Vel) (a : ℝ) (i : Idx) :
    (∫ y : Vel, f (x + a • y) * y i * M y) = a * mean a (D i f) x := by
  let g := fun y : Vel => f (x + a • y)
  have hg : ContDiff ℝ ∞ g := hf.smooth.comp (contDiff_const.add (contDiff_id.const_smul a))
  have hg' (y : Vel) : fderiv ℝ g y (axis i) = a * D i f (x + a • y) := by
    have hd := (hf.smooth.differentiable (by simp) (x + a • y)).hasFDerivAt.comp y
      (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul a).const_add x)
    rw [show fderiv ℝ g y = _ from hd.fderiv]
    simp [Pressure.D,xDeriv]
  have hm (y : Vel) : g y * fderiv ℝ M y (axis i) = -(f (x + a • y) * y i * M y) := by
    rw [fderiv_M,Expansion.inner_axis]
    unfold g
    ring
  have h₁ : Integrable (fun y => fderiv ℝ g y (axis i) * M y) := by
    simp_rw [hg',mul_assoc]
    exact ((mean_control (hf.coord i) a).integrable x).const_mul a
  have h₂ : Integrable (fun y => g y * fderiv ℝ M y (axis i)) := by
    simp_rw [hm]
    exact (coord_integrable hf x a i).neg
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := M) (v := axis i) h₁ h₂ ((mean_control hf a).integrable x)
    (fun z _ => hg.differentiable (by simp) z)
    (fun z _ => contDiff_M.differentiable (by simp) z)
  simp only [hm,hg',integral_neg,neg_inj] at hh
  rw [hh,mean,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc ..)

/-- The heat kernel derivative costs at most one inverse standard deviation. -/
theorem heat_gradient (hf : Slice f) (hb : ∀ z, |f z| ≤ B)
    (ht : 0 < t) (x : Vel) (i : Idx) :
    |heat t (D i f) x| ≤ (spread t)⁻¹ * (B * firstMoment) := by
  have ha : 0 < spread t := Real.sqrt_pos.mpr (by positivity)
  rw [← div_eq_inv_mul,le_div_iff₀' ha,heat,← abs_of_pos ha,← abs_mul,abs_of_pos ha,
    ← mean_parts hf,← Real.norm_eq_abs,firstMoment,← integral_const_mul]
  exact norm_integral_le_of_norm_le (firstMoment_integrable.const_mul B)
    (ae_of_all _ fun y => coord_bound hb _ y i)

end BoltzmannBlowup.Fluid.Thermal.Advection
