module

public import Landau.Threshold.Inversion
public import Landau.Threshold.Radial
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Frequency splitting for an integrable spatial section

Use the Fourier transform with kernel exp(−2πi x·ξ) and the homogeneous
Sobolev multiplier |ξ|^σ. The estimate does not require any inhomogeneous
L² assumption. The two constants below are the volume of the unit ball
and the L² norm of the exterior power. The variable radius in the estimate
permits both optimisation and the direct velocity-dependent splitting.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real FourierTransform
open scoped ENNReal
namespace Landau.Threshold

/-- L¹ norm of a spatial section. -/
def mass (f : Vel → ℂ) : ℝ := ∫ x, ‖f x‖

/-- The homogeneous Sobolev multiplier applied to the modulus of the transform. -/
def weightedHat (σ : ℝ) (f : Vel → ℂ) (ξ : Vel) : ℝ := ‖ξ‖ ^ σ * ‖𝓕 f ξ‖

/-- Squared density defining the homogeneous Sobolev seminorm. -/
def homSquare (σ : ℝ) (f : Vel → ℂ) (ξ : Vel) : ℝ := weightedHat σ f ξ ^ 2

/-- Homogeneous Sobolev seminorm with the above Fourier convention. -/
def homogeneous (σ : ℝ) (f : Vel → ℂ) : ℝ := √(∫ ξ, homSquare σ f ξ)

/-- The constant from the volume of the low-frequency ball. -/
def lowFactor : ℝ := 4 * π / 3

/-- The L² norm of the high-frequency weight outside the unit ball. -/
def highFactor (σ : ℝ) : ℝ := √(4 * π / (2 * σ - 3))

variable {a σ : ℝ} {f : Vel → ℂ}

/-- The mass is always nonnegative. -/
theorem mass_nonneg (f : Vel → ℂ) : 0 ≤ mass f := integral_nonneg fun _ => norm_nonneg _

/-- The seminorm is nonnegative. -/
theorem homogeneous_nonneg (σ : ℝ) (f : Vel → ℂ) : 0 ≤ homogeneous σ f := sqrt_nonneg _

/-- Squaring the seminorm gives the integral of the squared density. -/
theorem homogeneous_sq (σ : ℝ) (f : Vel → ℂ) :
    homogeneous σ f ^ 2 = ∫ ξ, homSquare σ f ξ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Cauchy–Schwarz in the normalisation needed for the two exterior integrals. -/
theorem cauchy {μ : Measure Vel} {u w : Vel → ℝ}
    (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) (hu' : ∀ x, 0 ≤ u x) (hw' : ∀ x, 0 ≤ w x) :
    (∫ x, u x * w x ∂μ) ≤ √(∫ x, u x ^ 2 ∂μ) * √(∫ x, w x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[μ] u from ae_of_all _ hu') (show 0 ≤ᵐ[μ] w from ae_of_all _ hw')
    (by simpa using hu) (by simpa using hw)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- On the low-frequency ball, use the L¹ to L∞ estimate of the forward transform. -/
theorem low_bound (ha : 0 < a) (hf : Integrable f) :
    IntegrableOn (fun ξ => ‖𝓕 f ξ‖) (exterior a)ᶜ ∧
      (∫ ξ in (exterior a)ᶜ, ‖𝓕 f ξ‖) ≤ lowFactor * a ^ 3 * mass f := by
  rw [compl_exterior]
  have hi : IntegrableOn (fun ξ => ‖𝓕 f ξ‖) (Metric.closedBall (0 : Vel) a) :=
    (continuous_fourier hf).norm.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Vel) a)
  have hc : IntegrableOn (fun _ => mass f) (Metric.closedBall (0 : Vel) a) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨hi, (integral_mono hi hc (fun ξ => norm_fourier_le_integral_norm f ξ)).trans_eq ?_⟩
  rw [setIntegral_const, smul_eq_mul, volume_low ha.le]
  rfl

/-- The high-frequency integral uses Cauchy–Schwarz and the exact norm of
the power, with the remaining integral bounded by the full seminorm. -/
theorem high_bound (hσ : 3 / 2 < σ) (ha : 0 < a) (hf : Integrable f)
    (hh : Integrable (homSquare σ f)) :
    IntegrableOn (fun ξ => ‖𝓕 f ξ‖) (exterior a) ∧
      (∫ ξ in exterior a, ‖𝓕 f ξ‖) ≤ highFactor σ * a ^ (3 / 2 - σ) * homogeneous σ f := by
  let u (ξ : Vel) := ‖ξ‖ ^ (-σ)
  have hu : MemLp u 2 (volume.restrict (exterior a)) :=
    (memLp_two_iff_integrable_sq (measurable_norm.pow_const (-σ)).aestronglyMeasurable).2
      (exterior_square hσ ha).1
  have hw : MemLp (weightedHat σ f) 2 volume :=
    (memLp_two_iff_integrable_sq
      ((measurable_norm.pow_const σ).mul (continuous_fourier hf).norm.measurable).aestronglyMeasurable).2 hh
  have he : EqOn (u * weightedHat σ f) (fun ξ => ‖𝓕 f ξ‖) (exterior a) := by
    intro ξ hξ
    have hp : 0 < ‖ξ‖ := ha.trans hξ
    change ‖ξ‖ ^ (-σ) * (‖ξ‖ ^ σ * ‖𝓕 f ξ‖) = _
    rw [← mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, one_mul]
  have hi : IntegrableOn (u * weightedHat σ f) (exterior a) :=
    hu.integrable_mul (hw.restrict _)
  refine ⟨hi.congr_fun he (measurableSet_exterior a), ?_⟩
  rw [← setIntegral_congr_fun (measurableSet_exterior a) he]
  have h := cauchy hu (hw.restrict _) (fun x => Real.rpow_nonneg (norm_nonneg x) _)
    (fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _))
  refine h.trans ?_
  have hpow : √(∫ x in exterior a, u x ^ 2) = highFactor σ * a ^ (3 / 2 - σ) :=
    (exterior_square hσ ha).2
  rw [← hpow]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral hh
    (ae_of_all _ (fun _ => sq_nonneg _)))) (Real.sqrt_nonneg _)

/-- Fourier splitting gives absolute convergence of the Fourier integral
and an explicit upper bound at each positive radius. -/
theorem split_fourier (hσ : 3 / 2 < σ) (ha : 0 < a) (hf : Integrable f)
    (hh : Integrable (homSquare σ f)) :
    Integrable (𝓕 f) ∧ (∫ ξ, ‖𝓕 f ξ‖) ≤
      lowFactor * a ^ 3 * mass f + highFactor σ * a ^ (3 / 2 - σ) * homogeneous σ f := by
  obtain ⟨hl, hl'⟩ := low_bound ha hf
  obtain ⟨hu, hu'⟩ := high_bound hσ ha hf hh
  have hi := hu.union hl
  rw [union_compl_self, integrableOn_univ] at hi
  refine ⟨hi.mono' (continuous_fourier hf).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl), ?_⟩
  rw [← integral_add_compl (measurableSet_exterior a) hi, add_comm]
  exact add_le_add hl' hu'

/-- The spatial essential supremum bound in the first step of the remark. -/
theorem split_essSup (hσ : 3 / 2 < σ) (ha : 0 < a) (hf : Integrable f)
    (hh : Integrable (homSquare σ f)) :
    essSup (fun x => ‖f x‖ₑ) volume ≤ ENNReal.ofReal
      (lowFactor * a ^ 3 * mass f + highFactor σ * a ^ (3 / 2 - σ) * homogeneous σ f) := by
  obtain ⟨hi, he⟩ := split_fourier hσ ha hf hh
  exact (essSup_le_fourier hf hi).trans (ENNReal.ofReal_le_ofReal he)

end Landau.Threshold
