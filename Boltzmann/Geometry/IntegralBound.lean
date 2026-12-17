module

public import Boltzmann.Conventions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounds for nonnegative integrals

We keep integrability and an upper bound together in Section 3
(`lem:geometry`). This ensures that an inequality for a real-valued
integral cannot be discharged by divergence.

Lemma 2 (`lem:geometry`). See `Geometry.IntegralBound.nonneg` and
`Geometry.IntegralBound.lintegral`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Filter

/-- An absolutely convergent integral bounded above by a real constant. -/
structure IntegralBound {α : Type*} [MeasurableSpace α] (f : α → ℝ) (C : ℝ)
    (μ : Measure α) : Prop where
  /-- Absolute convergence. -/
  integrable : Integrable f μ
  /-- Quantitative estimate. -/
  le : (∫ x, f x ∂μ) ≤ C

namespace IntegralBound

variable {α : Type*} [MeasurableSpace α] {f g : α → ℝ} {C D : ℝ} {μ : Measure α}

/-- Add two estimates on the same measure space. -/
theorem add (hf : IntegralBound f C μ) (hg : IntegralBound g D μ) :
    IntegralBound (fun x => f x + g x) (C + D) μ := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.le hg.le

/-- Increase the upper bound. -/
theorem trans (hf : IntegralBound f C μ) (h : C ≤ D) : IntegralBound f D μ :=
  ⟨hf.integrable, hf.le.trans h⟩

/-- Scale an estimate by a nonnegative constant. -/
theorem const_mul (hf : IntegralBound f C μ) {a : ℝ} (ha : 0 ≤ a) :
    IntegralBound (fun x => a * f x) (a * C) μ := by
  refine ⟨hf.integrable.const_mul a, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le ha

/-- Dominate a measurable, nonnegative function. -/
theorem mono (hf : IntegralBound f C μ) (hm : Measurable g) (h₀ : ∀ x, 0 ≤ g x)
    (h : ∀ x, g x ≤ f x) : IntegralBound g C μ := by
  have hg := hf.integrable.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (h₀ _)]
    exact h x)
  exact ⟨hg, (integral_mono hg hf.integrable h).trans hf.le⟩

/-- A nonnegative integral has a nonnegative upper bound. -/
theorem nonneg (hf : IntegralBound f C μ) (h₀ : ∀ x, 0 ≤ f x) : 0 ≤ C :=
  (integral_nonneg h₀).trans hf.le

/-- Version for the nonnegative Lebesgue integral. -/
theorem lintegral (hf : IntegralBound f C μ) (h₀ : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall h₀)]
  exact ENNReal.ofReal_le_ofReal hf.le

end IntegralBound
end Boltzmann.Geometry
