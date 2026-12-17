module

public import BoltzmannSoft.Conventions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Angular mass of the two shrinking caps

Section 2.5, `eq:gain` (2.9). The exceptional set consists of
cosines satisfying 1 − δ < |μ| ≤ 1. The integral of the angular
density over this set tends to zero for every fixed cutoff. In the
gain proof, a varying power majorant implements the same limit.

Main declarations `shrinking_cap_mass` and `Kernel.shrinking_caps`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft

/-- The mass near the endpoints tends to zero for any integrable
angular weight when the two endpoints form a null set. -/
theorem shrinking_cap_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x g : Ω → ℝ} (hx : Measurable x) (hi : Integrable g μ)
    (ho : ∀ᵐ ω ∂μ, |x ω| < 1) :
    Tendsto (fun δ : ℝ => ∫ ω in {ω | 1 - δ < |x ω|}, g ω ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let A := fun δ : ℝ => {ω | 1 - δ < |x ω|}
  have hm (δ : ℝ) : MeasurableSet (A δ) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hx)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0 : ℝ)) (F := fun δ => (A δ).indicator g) (f := fun _ => 0)
    (fun ω => ‖g ω‖)
    (Eventually.of_forall fun δ => (hi.indicator (hm δ)).aestronglyMeasurable)
    (Eventually.of_forall fun δ => ae_of_all _ fun ω => norm_indicator_le_norm_self _ _)
    hi.norm (ho.mono fun ω hω => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hω))]
        with δ hδ
      have hn : ¬ 1 - δ < |x ω| := by linarith only [hδ]
      exact (indicator_of_notMem (show ω ∉ A δ from hn) g).symm)
  rw [integral_zero] at h
  exact h.congr (fun δ => integral_indicator (hm δ))

/-- The unnormalised two-cap integral in §2.5 tends to zero. -/
theorem Kernel.shrinking_caps (k : Kernel) :
    Tendsto (fun δ : ℝ =>
      ∫ u in {u : ℝ | 1 - δ < |u|} ∩ Icc (-1 : ℝ) 1, k.b u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi : ∀ᵐ u ∂volume.restrict (Icc (-1 : ℝ) 1), |u| < 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (-1 : ℝ)),
      ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with u hu hn hp
    exact abs_lt.mpr ⟨lt_of_le_of_ne hu.1 hn.symm, lt_of_le_of_ne hu.2 hp⟩
  refine (shrinking_cap_mass (x := id) measurable_id k.b_integrable hi).congr (fun δ => ?_)
  rw [Measure.restrict_restrict (show MeasurableSet {u : ℝ | 1 - δ < |id u|} from
    measurableSet_lt measurable_const continuous_abs.measurable)]
  rfl

end BoltzmannSoft
