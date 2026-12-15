module

public import BoltzmannBlowup.Fluid.LerayEntropy.Weak

/-!
# Restriction and multiplication of weak L² limits

The compactness step of Remark 4, `sec:conclude`, uses a single
subsequence across different time windows. The weak limit persists
under restriction to measurable sets and multiplication by bounded
weights.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {f f' : ℕ → α → ℝ} {g g' w : α → ℝ} {A : ℝ}

/-- A bounded function multiplies a square-integrable function into L². -/
theorem memLp_bdd_mul {f : α → ℝ} (hf : MemLp f 2 μ)
    (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ A) :
    MemLp (fun z => w z * f z) 2 μ := by
  refine hf.of_le_mul (c := A) (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

namespace Weak

/-- Change representatives of either sequence or limit. -/
theorem congr (h : Weak μ f g) (hf : ∀ n, f' n =ᵐ[μ] f n) (hg : g' =ᵐ[μ] g) :
    Weak μ f' g' := by
  refine ⟨fun n => (memLp_congr_ae (hf n)).mpr (h.seq n),
    (memLp_congr_ae hg).mpr h.limit,fun ψ hψ => ?_⟩
  have he {a b : α → ℝ} (ha : a =ᵐ[μ] b) :
      (∫ z, a z * ψ z ∂μ) = ∫ z, b z * ψ z ∂μ :=
    integral_congr_ae (ha.mono fun _ hz => congrArg (· * _) hz)
  simp_rw [he hg,he (hf _)]
  exact h.test ψ hψ

/-- Restrict the weak limit to a measurable subset. -/
theorem restrict (h : Weak μ f g) {s : Set α} (hs : MeasurableSet s) :
    Weak (μ.restrict s) f g := by
  refine ⟨fun n => (h.seq n).mono_measure Measure.restrict_le_self,
    h.limit.mono_measure Measure.restrict_le_self,fun ψ hψ => ?_⟩
  have he (a : α → ℝ) :
      (∫ z, a z * s.indicator ψ z ∂μ) = ∫ z in s, a z * ψ z ∂μ := by
    simp_rw [← Set.indicator_mul_right s a ψ,integral_indicator hs]
  have hh := h.test _ ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hψ)
  simp_rw [he] at hh
  exact hh

/-- A bounded weight is also an admissible multiplier on the sequence. -/
theorem mul (h : Weak μ f g) (hw : Measurable w) (hb : ∀ᵐ z ∂μ, |w z| ≤ A) :
    Weak μ (fun i z => w z * f i z) (fun z => w z * g z) := by
  refine ⟨fun i => memLp_bdd_mul (h.seq i) hw hb,memLp_bdd_mul h.limit hw hb,fun ψ hψ => ?_⟩
  simp_rw [mul_assoc,mul_left_comm (w _) _ _]
  exact h.test _ (memLp_bdd_mul hψ hw hb)

end Weak

end BoltzmannBlowup.Fluid.LerayEntropy
