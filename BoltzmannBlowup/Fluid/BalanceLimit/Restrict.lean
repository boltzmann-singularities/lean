module

public import BoltzmannBlowup.Fluid.BalanceLimit.Strong

/-!
# Localisation to compact test supports

In the weak kinetic law of Remark 4 (`sec:conclude`), the renormalised
collision source only needs to converge on compact phase regions. A
bounded multiplier supported there gives convergence on the full slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
  {f : ℕ → X → ℝ} {g w : X → ℝ} {C : ℝ}

/-- Extend from a restricted measure by multiplication with the indicator. -/
theorem Strong.indicator (h : Strong (μ.restrict s) f g) (hs : MeasurableSet s) :
    Strong μ (fun i => s.indicator (f i)) (s.indicator g) := by
  refine ⟨fun i => (integrable_indicator_iff hs).mpr (h.terms i),
    (integrable_indicator_iff hs).mpr h.limit, ?_⟩
  refine h.convergence.congr fun i => ?_
  rw [← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,sub_zero,abs_zero]

/-- Multiply by a fixed bounded test and the time scaling factor. -/
theorem Strong.test (h : Strong μ f g) (d : ℝ) (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ C) :
    Strong μ (fun i x => d * f i x * w x) (fun x => d * g x * w x) := by
  have hbw : ∀ᵐ x ∂μ, ‖w x‖ ≤ C := ae_of_all _ hb
  have hi i := ((h.terms i).const_mul d).mul_bdd hw.aestronglyMeasurable hbw
  have hg := (h.limit.const_mul d).mul_bdd hw.aestronglyMeasurable hbw
  refine ⟨hi,hg,?_⟩
  have ht := h.convergence.const_mul (|d| * C)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_)
  rw [← integral_const_mul]
  refine integral_mono ((hi i).sub hg).abs (((h.terms i).sub h.limit).abs.const_mul _)
    (fun x => ?_)
  change |d * f i x * w x - d * g x * w x| ≤ |d| * C * |f i x - g x|
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)) (abs_nonneg _)

/-- Restriction of a slab in the phase variables. -/
abbrev localSlab (U : ℝ) (K : Set Phase) : Measure (ℝ × Phase) :=
  (volume.restrict (Icc 0 U)).prod ((volume.prod volume).restrict K)

/-- Tensor product of a measure with a restriction. -/
theorem prod_restrict_right {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite μ] [SFinite ν] (K : Set Y) :
    μ.prod (ν.restrict K) = (μ.prod ν).restrict (univ ×ˢ K) := by
  rw [← Measure.prod_restrict,Measure.restrict_univ]

/-- The localised measurement is dominated by the full one. -/
theorem local_le (U : ℝ) (K : Set Phase) : localSlab U K ≤ Renormalized.slab 0 U :=
  Measure.prod_mono le_rfl Measure.restrict_le_self

/-- Apply the kinetic test to sources converging on compact sets. -/
theorem source_test {U : ℝ} {S : ℕ → ℝ × Phase → ℝ} {s : ℝ × Phase → ℝ}
    (h : ∀ K : Set Phase, IsCompact K → Strong (localSlab U K) S s)
    (d : ℝ) {φ : ℝ × Phase → ℝ} (hφ : Renormalized.Test φ) :
    Strong (Renormalized.slab 0 U) (fun i z => d * S i z * φ z)
      (fun z => d * s z * φ z) := by
  let K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.2.isCompact.image continuous_snd
  have he := h K hK
  rw [localSlab,prod_restrict_right] at he
  obtain ⟨R,hr⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hb (z : ℝ × Phase) : |φ z| ≤ R := hr z
  have hi := (he.indicator (by rw [univ_prod]; exact measurable_snd hK.measurableSet)).test d
    hφ.1.continuous.measurable hb
  have eq (g : ℝ × Phase → ℝ) (z : ℝ × Phase) :
      d * (univ ×ˢ K).indicator g z * φ z = d * g z * φ z := by
    by_cases hz : φ z = 0
    · rw [hz,mul_zero,mul_zero]
    · rw [indicator_of_mem (show z ∈ univ ×ˢ K from
        ⟨trivial,⟨z,subset_closure (Function.mem_support.mpr hz),rfl⟩⟩)]
  simpa only [eq] using hi

end BoltzmannBlowup.Fluid.Global.Passage
