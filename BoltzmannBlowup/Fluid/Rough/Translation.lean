module

public import BoltzmannBlowup.Fluid.Rough.Average
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Continuity and contraction of translations and averages

We deduce the spatial estimates needed in `eq:profile` directly on
Lᵖ representatives, including continuity of the averaging scale down
to zero. The input path need not select jointly measurable representatives.

Remark 2 after Theorem 1. Main declarations
`shift_cont`, `moll_contract`, `moll_cont`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

/-- Spatial translation of a representative. -/
def shift (z : Vel) (f : Vel → Vel) : Vel → Vel := fun x => f (x - z)

variable {p : ℝ≥0∞} {f g : Vel → Vel} {a b : ℝ}

/-- Translation preserves Lᵖ membership. -/
theorem shift_mem (hf : MemLp f p volume) (z : Vel) : MemLp (shift z f) p volume :=
  hf.comp_measurePreserving (measurePreserving_sub_right volume z)

/-- Translation is an isometry in Lᵖ. -/
theorem shift_norm (hf : MemLp f p volume) (z : Vel) : lp p (shift z f) = lp p f :=
  congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (measurePreserving_sub_right volume z))

/-- The distance between translates depends only on the increment. -/
theorem shift_dist (hf : MemLp f p volume) (y z : Vel) :
    lp p (shift y f - shift z f) = lp p (shift (y - z) f - f) := by
  rw [← shift_norm ((shift_mem hf (y-z)).sub hf) z]
  congr 1
  funext x
  simp only [shift, Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Strong continuity of translations. -/
theorem shift_cont (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    Continuous (fun z : Vel => lp p (shift z f - f)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let σ : Vel → C(Vel, Vel) := fun z => ⟨fun x => x - z, by fun_prop⟩
  have hc : Continuous σ :=
    ContinuousMap.continuous_of_continuous_uncurry _ (show Continuous (fun p : Vel × Vel =>
      p.2 - p.1) by fun_prop)
  have hm (z : Vel) : MeasurePreserving (σ z) volume volume :=
    measurePreserving_sub_right volume z
  let F := hf.toLp f
  have hh := (show Continuous (fun _ : Vel => F) from continuous_const).compMeasurePreservingLp
    hc hm ht
  apply (hh.sub (show Continuous (fun _ : Vel => F) from continuous_const) |>.norm).congr
  intro z
  change ‖Lp.compMeasurePreserving (σ z) (hm z) F - F‖ = _
  rw [Lp.norm_def, lp, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  exact ((Lp.coeFn_compMeasurePreserving F (hm z)).trans
    ((hm z).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)).sub hf.coeFn_toLp

private theorem shift_meas (hf : MemLp f p volume) (a : ℝ) :
    AEStronglyMeasurable (Function.uncurry fun z => shift (a • z) f) (weight.prod volume) := by
  have h : QuasiMeasurePreserving (fun z : Vel × Vel => z.2 - a • z.1)
      (weight.prod volume) volume :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop)
      (ae_of_all _ fun z => (measurePreserving_sub_right volume (a • z)).quasiMeasurePreserving)
  exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving h

/-- Averaging a single field contracts its norm. -/
theorem moll_bound (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) (a : ℝ) :
    (∀ᵐ x ∂volume, Integrable (fun z => shift (a • z) f x) weight) ∧
    MemLp (moll a f) p volume ∧ lp p (moll a f) ≤ lp p f :=
  average_bound hp ht ENNReal.toReal_nonneg (shift_meas hf a)
    (ae_of_all _ fun z => ⟨shift_mem hf (a • z), (shift_norm hf (a • z)).le⟩)

/-- A uniform estimate on translated slices gives the same estimate
on the two mollifications. -/
theorem moll_estimate (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume)
    (hg : MemLp g p volume) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ z ∂weight, lp p (shift (a • z) f - shift (b • z) g) ≤ B) :
    lp p (moll a f - moll b g) ≤ B := by
  let F := fun z : Vel => shift (a • z) f - shift (b • z) g
  have hm : AEStronglyMeasurable (Function.uncurry F) (weight.prod volume) :=
    (shift_meas hf a).sub (shift_meas hg b)
  obtain ⟨_, _, he⟩ := average_bound hp ht hB hm
    (h.mono fun z hz => ⟨(shift_mem hf _).sub (shift_mem hg _), hz⟩)
  have ha : moll a f - moll b g =ᵐ[volume] fun x => ∫ z, F z x ∂weight := by
    filter_upwards [(moll_bound hp ht hf a).1, (moll_bound hp ht hg b).1] with x hx hx'
    exact (integral_sub hx hx').symm
  exact (congrArg ENNReal.toReal (eLpNorm_congr_ae ha)).le.trans he

/-- Contraction of distances at a fixed translation scale. -/
theorem moll_contract (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume)
    (hg : MemLp g p volume) (a : ℝ) :
    lp p (moll a f - moll a g) ≤ lp p (f - g) :=
  moll_estimate hp ht hf hg ENNReal.toReal_nonneg
    (ae_of_all _ fun z => (shift_norm (hf.sub hg) (a • z)).le)

/-- Continuous dependence on the translation scale, including the
zero scale. -/
theorem moll_cont (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) (b : ℝ) :
    Tendsto (fun a => lp p (moll a f - moll b f)) (𝓝 b) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : lp p (shift 0 f - f) = 0 := by
    simp [lp, show shift 0 f = f by funext x; simp [shift]]
  have hc := (shift_cont hp ht hf).continuousAt (x := 0)
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds b (half_pos hδ)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ lp p _ from ENNReal.toReal_nonneg)]
  refine lt_of_le_of_lt (moll_estimate hp ht hf hf (half_pos hε).le ?_) (half_lt_self hε)
  filter_upwards [weight_support] with z hz
  rw [shift_dist hf, ← sub_smul]
  have hx : dist ((a - b) • z) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
    rw [Metric.mem_ball, Real.dist_eq] at ha
    nlinarith only [ha, mul_le_mul_of_nonneg_left hz (abs_nonneg (a-b))]
  have h₁ := hh hx
  rw [Real.dist_eq, he, sub_zero] at h₁
  exact (le_abs_self _).trans h₁.le

end BoltzmannBlowup.Fluid.Rough
