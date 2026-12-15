module

public import BoltzmannBlowup.Fluid.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Absolute estimates for the gain and density

Section 4, `eq:mass` and `eq:gain`. We use extended integrals for the
estimates, so finiteness follows from the estimate itself. The lemmas
`IntegralBound.integrable` and `IntegralBound.abs_le` recover the
Bochner statements for measurable slices and the signed integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Gain

/-- An absolute integral bound, with finiteness built into the conclusion. -/
structure IntegralBound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (B : ℝ) : Prop where
  /-- The real bound is nonnegative. -/
  nonneg : 0 ≤ B
  /-- The integral of the absolute value is at most the given bound. -/
  le : (∫⁻ x, ENNReal.ofReal |f x| ∂μ) ≤ ENNReal.ofReal B

namespace IntegralBound

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f g u : α → ℝ} {A B c : ℝ}

/-- On a measurable function an absolute bound implies integrability. -/
theorem integrable (h : IntegralBound μ f B) (hm : Measurable f) : Integrable f μ := by
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  simp only [Real.norm_eq_abs]
  exact h.le.trans_lt ENNReal.ofReal_lt_top

/-- The absolute integral in real scalars. -/
theorem integral_abs_le (h : IntegralBound μ f B) : (∫ x, |f x| ∂μ) ≤ B := by
  by_cases hi : Integrable (fun x => |f x|) μ
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg _)
      hi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le).trans_eq
      (ENNReal.toReal_ofReal h.nonneg)
  · rw [integral_undef hi]
    exact h.nonneg

/-- Signed integral version of the estimate. -/
theorem abs_le (h : IntegralBound μ f B) : |∫ x, f x ∂μ| ≤ B := by
  have hn := norm_integral_le_integral_norm (μ := μ) f
  simp only [Real.norm_eq_abs] at hn
  exact hn.trans h.integral_abs_le

/-- A nonnegative integrable majorant gives an absolute bound. -/
theorem of_nonneg (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (h : (∫ x, f x ∂μ) ≤ B) : IntegralBound μ f B := by
  refine ⟨(integral_nonneg hf).trans h, ?_⟩
  simp only [abs_of_nonneg (hf _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  exact ENNReal.ofReal_le_ofReal h

/-- A bound can always be increased. -/
theorem enlarge (h : IntegralBound μ f A) (hab : A ≤ B) : IntegralBound μ f B :=
  ⟨h.nonneg.trans hab, h.le.trans (ENNReal.ofReal_le_ofReal hab)⟩

/-- Almost everywhere comparison of absolute values. -/
theorem mono_ae (h : IntegralBound μ f B) (hgf : ∀ᵐ x ∂μ, |g x| ≤ |f x|) :
    IntegralBound μ g B :=
  ⟨h.nonneg, (lintegral_mono_ae (hgf.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)).trans h.le⟩

/-- A pointwise majorant also controls the integral. -/
theorem mono (h : IntegralBound μ f B) (hgf : ∀ x, |g x| ≤ f x) : IntegralBound μ g B :=
  h.mono_ae (ae_of_all _ fun x => (hgf x).trans (le_abs_self _))

/-- A nonnegative multiplicative constant can be placed outside. -/
theorem const_mul (h : IntegralBound μ f B) (hc : 0 ≤ c) :
    IntegralBound μ (fun x => c * f x) (c * B) := by
  refine ⟨mul_nonneg hc h.nonneg, ?_⟩
  simp only [abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h.le _

/-- Estimate a function dominated by a multiple of the integrand. -/
theorem dom (h : IntegralBound μ f B) (hc : 0 ≤ c) (hg : ∀ x, |g x| ≤ c * f x) :
    IntegralBound μ g (c * B) :=
  (h.const_mul hc).mono hg

/-- The triangle inequality, stated so the new integrand can be a restriction. -/
theorem add_of_le (hf : IntegralBound μ f A) (hg : IntegralBound μ g B)
    (hm : Measurable f) (hu : ∀ x, |u x| ≤ |f x| + |g x|) : IntegralBound μ u (A + B) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, ?_⟩
  refine (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hu x))).trans ?_
  simp only [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  rw [lintegral_add_left (by fun_prop), ENNReal.ofReal_add hf.nonneg hg.nonneg]
  exact add_le_add hf.le hg.le

/-- Sum of two bounds. -/
theorem add (hf : IntegralBound μ f A) (hg : IntegralBound μ g B) (hm : Measurable f) :
    IntegralBound μ (fun x => f x + g x) (A + B) :=
  hf.add_of_le hg hm (fun _ => abs_add_le _ _)

/-- Precomposition with a measure-preserving transformation. -/
theorem comp {β : Type*} [MeasurableSpace β] {ν : Measure β} {φ : β → α}
    (h : IntegralBound μ f B) (hp : MeasurePreserving φ ν μ) (hm : Measurable f) :
    IntegralBound ν (fun x => f (φ x)) B := by
  refine ⟨h.nonneg, ?_⟩
  exact (hp.lintegral_comp (show Measurable (fun x => ENNReal.ofReal |f x|) by fun_prop)).trans_le
    h.le

end IntegralBound

end BoltzmannBlowup.Fluid.Gain
