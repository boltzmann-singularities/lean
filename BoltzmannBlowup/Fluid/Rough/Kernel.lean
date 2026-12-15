module

public import BoltzmannBlowup.Fluid.Rough.Weak
public import BoltzmannBlowup.Fluid.Space.Cutoff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A spatial averaging kernel for rough profiles

A fixed compactly supported probability measure gives all the
mollifications in Remark 2 after `th:main`. Dilations act on the
translation distance, including a zero distance at which averaging
is the identity.

The main declarations for `eq:profile` are
`kernel`, `weight`, `moll`, `rescale_moll` and `moll_scaled`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

/-- Normalised smooth radial kernel of support radius two. -/
def kernel : Vel → ℝ := unitCut.normed volume

/-- Probability measure used for taking spatial averages. -/
def weight : Measure Vel := volume.withDensity (fun x => ENNReal.ofReal (kernel x))

/-- Nonnegativity of the averaging kernel. -/
theorem kernel_nonneg (x : Vel) : 0 ≤ kernel x := unitCut.nonneg_normed x

/-- Smoothness of the kernel. -/
theorem kernel_smooth : ContDiff ℝ ∞ kernel := unitCut.contDiff_normed

/-- The support is compact. -/
theorem kernel_compact : HasCompactSupport kernel := unitCut.hasCompactSupport_normed

/-- The kernel has unit mass. -/
instance weight_probability : IsProbabilityMeasure weight := by
  constructor
  rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable kernel volume from unitCut.integrable_normed (μ := volume))
      (ae_of_all _ kernel_nonneg), kernel, ContDiffBump.integral_normed, ENNReal.ofReal_one]

/-- Almost all translations belong to the fixed support ball. -/
theorem weight_support : ∀ᵐ z ∂weight, ‖z‖ ≤ 2 := by
  rw [weight, ae_withDensity_iff kernel_smooth.continuous.measurable.ennreal_ofReal]
  refine ae_of_all _ fun z hz => ?_
  have hk : kernel z ≠ 0 := fun h => hz (by simp [h])
  rw [kernel, ← Function.mem_support, ContDiffBump.support_normed_eq,
    Metric.mem_ball, dist_zero_right] at hk
  exact hk.le

/-- Express a weighted integral by its kernel density. -/
theorem weight_integral (g : Vel → Vel) :
    (∫ z, g z ∂weight) = ∫ z, kernel z • g z := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul
    kernel_smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (kernel_nonneg _)]

/-- A mollification at translation scale a. -/
def moll (a : ℝ) (f : Vel → Vel) (x : Vel) : Vel :=
  ∫ z, f (x - a • z) ∂weight

/-- At zero scale the spatial average is the original field. -/
theorem moll_zero (f : Vel → Vel) : moll 0 f = f := by
  funext x
  simp [moll]

/-- Spatial averaging and rescaling commute with the corresponding
change of translation scale. -/
theorem rescale_moll {r : ℝ} (hr : 0 < r) (a : ℝ) (f : Vel → Vel) :
    rescale r (moll a f) = moll (a/r) (rescale r f) := by
  funext x
  simp only [moll, rescale, smul_sub, smul_smul, mul_div_cancel₀ _ hr.ne', integral_smul]

/-- Kernel at a positive spatial scale. -/
def scaled (a : ℝ) (x : Vel) : ℝ := (a^3)⁻¹ * kernel (a⁻¹ • x)

/-- Smoothness of every scaled kernel. -/
theorem scaled_smooth (a : ℝ) : ContDiff ℝ ∞ (scaled a) :=
  contDiff_const.mul (kernel_smooth.comp (show ContDiff ℝ ∞ (fun x : Vel => a⁻¹ • x)
    by fun_prop))

/-- Compact support of every positively scaled kernel. -/
theorem scaled_compact {a : ℝ} (ha : 0 < a) : HasCompactSupport (scaled a) :=
  (kernel_compact.comp_smul (inv_ne_zero ha.ne')).mul_left

/-- Change variables from translation parameter to physical distance. -/
theorem moll_scaled {a : ℝ} (ha : 0 < a) (f : Vel → Vel) (x : Vel) :
    moll a f x = ∫ y, scaled a y • f (x - y) := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Vel => kernel (a⁻¹ • y) • f (x - y)) a (hR := ha.le)
  simp only [inv_smul_smul₀ ha.ne', show Module.finrank ℝ Vel = 3 by simp [Vel]] at h
  rw [moll, weight_integral, h]
  simp only [scaled, mul_smul, integral_smul]

end BoltzmannBlowup.Fluid.Rough
