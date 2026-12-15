module

public import BoltzmannBlowup.Fluid.Renormalized.Finite

/-!
# Fatou lower bounds for entropy and production

In Remark 4, `sec:conclude`, both terms in the entropy balance
pass to lower bounds along the approximation. Theorem `fatou`
retains almost everywhere finiteness of the lower limit as well,
to rule out infinite production at pairs with a single zero product.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Renormalized

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {a b C : ℝ} {A B : ℕ → ℝ} {f : α → ℝ} {F : ℕ → α → ℝ}

/-- Every strict lower bound for a also holds eventually for the sequence. -/
def Lower (a : ℝ) (A : ℕ → ℝ) := ∀ r < a, ∀ᶠ n in atTop, r < A n

/-- A common upper bound passes to the limit. -/
theorem Lower.le (h : Lower a A) (hb : ∀ n, A n ≤ C) : a ≤ C := by
  by_contra! ha
  obtain ⟨n,hn⟩ := (h _ ha).exists
  exact hn.not_ge (hb n)

/-- Addition preserves lower limits in the required direction. -/
theorem Lower.add (ha : Lower a A) (hb : Lower b B) :
    Lower (a+b) (fun n => A n + B n) := by
  intro r hr
  filter_upwards [ha ((r+a-b)/2) (by linarith only [hr]),
    hb ((r+b-a)/2) (by linarith only [hr])] with n hn hm
  linarith only [hn,hm]

/-- Scaling by the positive collision rate preserves lower bounds. -/
theorem Lower.scale (ha : Lower a A) (hC : 0 < C) :
    Lower (C*a) (fun n => C*A n) := by
  intro r hr
  filter_upwards [ha (r/C) ((div_lt_iff₀' hC).mpr hr)] with n hn
  exact (div_lt_iff₀' hC).mp hn

/-- Extended-real lower limit at a point, prior to proving finiteness. -/
def lowerValue (F : ℕ → α → ℝ) (x : α) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (F n x)) atTop

/-- Integral lower semicontinuity, integrability of the limit and
finiteness of the pointwise lower limit almost everywhere. -/
theorem fatou (hi : ∀ n, Integrable (F n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] F n)
    (hb : ∀ n, (∫ x, F n x ∂μ) ≤ C) (hm : Measurable f) (hp : 0 ≤ᵐ[μ] f)
    (hl : ∀ᵐ x ∂μ, ENNReal.ofReal (f x) ≤ lowerValue F x) :
    Integrable f μ ∧ Lower (∫ x, f x ∂μ) (fun n => ∫ x, F n x ∂μ) ∧
    ∀ᵐ x ∂μ, lowerValue F x < ∞ := by
  let g (n : ℕ) (x : α) := ENNReal.ofReal (F n x)
  have hg (n : ℕ) : AEMeasurable (g n) μ :=
    (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h₁ : (∫⁻ x, lowerValue F x ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (∫ x, F n x ∂μ)) atTop := by
    have he (n : ℕ) : ENNReal.ofReal (∫ x, F n x ∂μ) = ∫⁻ x, g n x ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)
    simp_rw [he]
    exact lintegral_liminf_le' hg
  have h₂ : (∫⁻ x, lowerValue F x ∂μ) < ∞ := by
    have he := liminf_le_liminf (f := atTop) (u := fun _ => ENNReal.ofReal C)
      (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hb n))
    exact lt_of_le_of_lt (h₁.trans (he.trans_eq (liminf_const _))) ENNReal.ofReal_lt_top
  have h₃ := lintegral_mono_ae hl
  have h₄ := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hp).mp
    (lt_of_le_of_lt h₃ h₂).ne
  refine ⟨h₄,?_,ae_lt_top' (AEMeasurable.liminf hg) h₂.ne⟩
  intro r hr
  by_cases hr' : r < 0
  · exact Eventually.of_forall fun n => hr'.trans_le (integral_nonneg_of_ae (hn n))
  have he := (ENNReal.ofReal_lt_ofReal_iff ((not_lt.mp hr').trans_lt hr)).mpr hr
  rw [ofReal_integral_eq_lintegral_ofReal h₄ hp] at he
  filter_upwards [eventually_lt_of_lt_liminf (he.trans_le (h₃.trans h₁))] with n h
  exact lt_of_not_ge fun h' => h.not_ge (ENNReal.ofReal_le_ofReal h')

end BoltzmannBlowup.Fluid.Renormalized
