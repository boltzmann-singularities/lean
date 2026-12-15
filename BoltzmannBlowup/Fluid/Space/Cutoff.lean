module

public import BoltzmannBlowup.Fluid.Space.Tails
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Spatial cutoffs in the profile space

The construction in §3 (`eq:net`) uses the density of compactly supported
smooth fields in X. We first truncate without preserving divergence. The
critical L³ norm of the derivative of the cutoff is independent of scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {u : Vel → Vel} {R : ℝ}

/-- Every compactly supported smooth field is a smooth representative in X. -/
theorem memX_of_compact (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : MemX u := by
  refine ⟨hu, hu.continuous.memLp_of_hasCompactSupport hc, fun i => ?_⟩
  exact ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (axis i))

/-- Base bump equal to one on the closed unit ball in three dimensions. -/
def unitCut : ContDiffBump (0 : Vel) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth cutoff scaled to the ball of radius R. -/
def spatialCut (R : ℝ) (x : Vel) : ℝ := unitCut (R⁻¹ • x)

/-- Derivative of the cutoff in the i-th spatial coordinate. -/
def cutDerivative (R : ℝ) (i : Fin 3) (x : Vel) : ℝ :=
  fderiv ℝ (spatialCut R) x (axis i)

/-- Smoothness of the rescaled bump. -/
theorem spatialCut_smooth (R : ℝ) : ContDiff ℝ ∞ (spatialCut R) :=
  unitCut.contDiff.comp (show ContDiff ℝ ∞ (fun x : Vel => R⁻¹ • x) by fun_prop)

/-- Compact support is preserved at every positive cutoff radius. -/
theorem spatialCut_compact (hR : 0 < R) : HasCompactSupport (spatialCut R) :=
  unitCut.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

/-- The cutoff is identically one inside the ball. -/
theorem spatialCut_one {x : Vel} (hx : ‖x‖ < R) : spatialCut R x = 1 := by
  have hR := (norm_nonneg _).trans_lt hx
  apply unitCut.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
  exact (div_le_one hR).mpr hx.le

/-- The differentiated factor vanishes inside the ball. -/
theorem cutDerivative_zero (i : Fin 3) {x : Vel} (hx : ‖x‖ < R) : cutDerivative R i x = 0 := by
  have h : spatialCut R =ᶠ[𝓝 x] Function.const Vel 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)]
      with y hy using spatialCut_one hy
  rw [cutDerivative, h.fderiv_eq, fderiv_const]
  rfl

/-- The differentiated cutoff has a finite L³ norm. -/
theorem cutDerivative_mem (hR : 0 < R) (i : Fin 3) : MemLp (cutDerivative R i) 3 volume :=
  (((spatialCut_smooth R).continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport ((spatialCut_compact hR).fderiv_apply ℝ (axis i))

/-- Differentiating the rescaling contributes the inverse radius. -/
theorem cutDerivative_eq (R : ℝ) (i : Fin 3) :
    cutDerivative R i = R⁻¹ • (fun x : Vel => cutDerivative 1 i (R⁻¹ • x)) := by
  funext x
  have hc : ContDiff ℝ ∞ (⇑unitCut) := unitCut.contDiff
  have h := ((hc.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)
  change fderiv ℝ (⇑unitCut ∘ (fun z : Vel => R⁻¹ • z)) x (axis i) =
    R⁻¹ * cutDerivative 1 i (R⁻¹ • x)
  rw [h.fderiv]
  have he : spatialCut 1 = ⇑unitCut := by funext y; simp [spatialCut]
  simp [cutDerivative, he]

/-- The critical spatial scaling of the L³ norm. -/
theorem cutDerivative_norm (hR : 0 < R) (i : Fin 3) :
    (eLpNorm (cutDerivative R i) 3 volume).toReal =
      (eLpNorm (cutDerivative 1 i) 3 volume).toReal := by
  rw [cutDerivative_eq R, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    real_eLpNorm_dilate (cutDerivative_mem zero_lt_one i) (inv_pos.mpr hR),
    ENNReal.toReal_ofNat, ← mul_assoc, show (-(3:ℝ)/3) = -1 by norm_num,
    Real.rpow_neg_one, mul_inv_cancel₀ (inv_ne_zero hR.ne'), one_mul]

/-- Exponents for the product of a derivative of the cutoff and a field in X. -/
theorem holder_three_six : ENNReal.HolderTriple 3 6 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- Hölder for a scalar function and a vector field in the relevant exponents. -/
theorem holder_three_six_bound {μ : Measure Vel} {g : Vel → ℝ} {f : Vel → Vel}
    (hg : MemLp g 3 μ) (hf : MemLp f 6 μ) :
    MemLp (g • f) 2 μ ∧
    (eLpNorm (g • f) 2 μ).toReal ≤ (eLpNorm g 3 μ).toReal * (eLpNorm f 6 μ).toReal := by
  have := holder_three_six
  refine ⟨hg.smul hf, ?_⟩
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hf.aestronglyMeasurable)

/-- The product with the cutoff is smooth with compact support. -/
theorem spatialCut_mem (hu : MemX u) (hR : 0 < R) : MemX (spatialCut R • u) :=
  memX_of_compact ((spatialCut_smooth R).smul hu.1) (spatialCut_compact hR).smul_right

/-- Cutting off a field keeps exactly its values inside the ball and
costs at most the norm of its tail. -/
theorem spatialCut_error (R : ℝ) (v : Vel → Vel) (x : Vel) :
    ‖(spatialCut R • v - v) x‖ ≤ ‖outside R v x‖ := by
  by_cases hx : ‖x‖ < R
  · simp [spatialCut_one hx]
  rw [outside, indicator_of_mem (show x ∈ (Metric.ball (0 : Vel) R)ᶜ by simp [hx]),
    show (spatialCut R • v - v) x = (spatialCut R x - 1) • v x from by simp [sub_smul], norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_eq_abs]
  unfold spatialCut
  have h₁ : 0 ≤ unitCut (R⁻¹ • x) := unitCut.nonneg
  have h₂ : unitCut (R⁻¹ • x) ≤ 1 := unitCut.le_one
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Derivative of the error as a sum of the discarded gradient and
a product supported where the cutoff changes. -/
theorem spatialCut_error_deriv (hu : MemX u) (hR : 0 < R) (i : Fin 3) :
    spatialDerivative i (spatialCut R • u - u) =
      (spatialCut R • spatialDerivative i u - spatialDerivative i u) +
        cutDerivative R i • outside R u := by
  rw [spatialDerivative_sub i (spatialCut_mem hu hR).differentiable hu.differentiable]
  funext x
  have h : cutDerivative R i x • outside R u x = cutDerivative R i x • u x := by
    by_cases hx : ‖x‖ < R
    · simp [cutDerivative_zero i hx]
    · simp [outside, Metric.mem_ball, hx]
  simp only [Pi.sub_apply, Pi.smul_apply', Pi.add_apply, h]
  unfold spatialDerivative cutDerivative
  rw [fderiv_smul (((spatialCut_smooth R).differentiable (by simp)) x) (hu.differentiable x)]
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

/-- The derivative error is controlled by the L² and L⁶ tails of a field. -/
theorem spatialCut_error_deriv_bound (hu : MemX u) (hR : 0 < R) (i : Fin 3) :
    (eLpNorm (spatialDerivative i (spatialCut R • u - u)) 2 volume).toReal ≤
      (eLpNorm (outside R (spatialDerivative i u)) 2 volume).toReal +
      (eLpNorm (cutDerivative 1 i) 3 volume).toReal *
        (eLpNorm (outside R u) 6 volume).toReal := by
  have hm := outside_memLp (hu.2.2 i) R
  obtain ⟨hi, hb⟩ := holder_three_six_bound (cutDerivative_mem hR i) (outside_memLp hu.2.1 R)
  rw [cutDerivative_norm hR] at hb
  rw [spatialCut_error_deriv hu hR]
  have ha : AEStronglyMeasurable
      (spatialCut R • spatialDerivative i u - spatialDerivative i u) volume :=
    ((spatialCut_smooth R).continuous.aestronglyMeasurable.smul
      (hu.2.2 i).aestronglyMeasurable).sub (hu.2.2 i).aestronglyMeasurable
  have ha' := hm.mono ha (ae_of_all _ (spatialCut_error R (spatialDerivative i u)))
  exact (real_eLpNorm_add_le (by norm_num) ha' hi).trans
    (add_le_add (real_eLpNorm_mono ha hm (spatialCut_error _ _)) hb)

end BoltzmannBlowup.Fluid
