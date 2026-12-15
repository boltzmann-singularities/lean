module

public import BoltzmannBlowup.Fluid.Space.Dilation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Control of Lᵖ tails in velocity or position

The tail estimates used to pass from compactly supported functions to
the space of `eq:profile` follow from dominated convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure α} {p : ℝ≥0∞}

/-- A real Lᵖ norm as an integral of powers, for positive finite p. -/
theorem real_eLpNorm_eq {f : α → E} (hf : MemLp f p μ) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    (eLpNorm f p μ).toReal = (∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm hp ht, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

/-- Comparison between real Lᵖ norms allowing different target spaces. -/
theorem real_eLpNorm_mono {f : α → E} {g : α → F} (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    (eLpNorm f p μ).toReal ≤ (eLpNorm g p μ).toReal :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono hf h)

/-- Dominated convergence of real Lᵖ norms to zero. -/
theorem tendsto_real_eLpNorm_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → E} {g : α → F} (hp : p ≠ 0) (ht : p ≠ ⊤) (hg : MemLp g p μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ ‖g x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 0)) :
    Tendsto (fun i => (eLpNorm (f i) p μ).toReal) l (𝓝 0) := by
  have hpos := ENNReal.toReal_pos hp ht
  have hi : Tendsto (fun i => ∫ x, ‖f i x‖ ^ p.toReal ∂μ) l (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ ^ p.toReal)
      ?_ ?_ (hg.integrable_norm_rpow hp ht) ?_
    · filter_upwards [hm, hfg] with i hfi hbi
      exact ((hg.mono hfi hbi).integrable_norm_rpow hp ht).aestronglyMeasurable
    · filter_upwards [hfg] with i hbi
      filter_upwards [hbi] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx hpos.le
    · filter_upwards [hlim] with x hx
      simpa only [norm_zero, Real.zero_rpow hpos.ne'] using hx.norm.rpow_const (Or.inr hpos.le)
  rw [integral_zero] at hi
  have htend := hi.rpow_const (Or.inr (inv_pos.mpr hpos).le)
  rw [Real.zero_rpow (inv_pos.mpr hpos).ne'] at htend
  refine htend.congr' ?_
  filter_upwards [hm, hfg] with i hfi hbi
  exact (real_eLpNorm_eq (hg.mono hfi hbi) hp ht).symm

/-- A function restricted to the complement of the open ball of radius R. -/
def outside (R : ℝ) (f : Vel → E) : Vel → E := (Metric.ball (0 : Vel) R)ᶜ.indicator f

/-- Restricting to a tail preserves finite norms. -/
theorem outside_memLp {f : Vel → E} (hf : MemLp f p volume) (R : ℝ) :
    MemLp (outside R f) p volume :=
  hf.indicator measurableSet_ball.compl.nullMeasurableSet

/-- Finite Lᵖ norms have small tails. -/
theorem outside_tendsto {f : Vel → E} (hf : MemLp f p volume) (hp : p ≠ 0) (ht : p ≠ ⊤) :
    Tendsto (fun R => (eLpNorm (outside R f) p volume).toReal) atTop (𝓝 0) := by
  refine tendsto_real_eLpNorm_zero hp ht hf
    (.of_forall fun R => (outside_memLp hf R).aestronglyMeasurable)
    (.of_forall fun R => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) ?_
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ‖x‖] with R hR
  simp [outside, Metric.mem_ball, hR]

end BoltzmannBlowup.Fluid
