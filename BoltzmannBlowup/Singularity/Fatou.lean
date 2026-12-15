module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Passing a pointwise lower barrier through a velocity integral

A version of Fatou's lemma for §2, replacing the moving cut-off. Only
the lower barrier needs to converge. Neither a rate nor a uniform bound
on the velocity tails of the solution is assumed.

§2.6, `eq:sing` (1.3). Main declaration `integral_atTop_of_barrier`.
-/

@[expose] public section
open Filter MeasureTheory Topology
open scoped ENNReal

namespace BoltzmannBlowup

/-- If a nonnegative lower barrier converges pointwise to a nonintegrable
measurable profile, the actual integrals tend to infinity. Integrability
before the limit prevents the default value of the Bochner integral. -/
theorem integral_atTop_of_barrier {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {F G : ι → X → ℝ} {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (hn : 0 ≤ᵐ[μ] g) (hdiv : ¬ Integrable g μ)
    (hm : ∀ t, AEMeasurable (G t) μ)
    (hlim : ∀ w, Tendsto (fun t => G t w) l (𝓝 (g w)))
    (hF : ∀ᶠ t in l, Integrable (F t) μ ∧ ∀ w, 0 ≤ G t w ∧ G t w ≤ F t w) :
    Tendsto (fun t => ∫ w, F t w ∂μ) l atTop := by
  have htop : (∫⁻ w, ENNReal.ofReal (g w) ∂μ) = ∞ := by
    exact eq_top_iff.mpr (le_of_not_gt fun h => hdiv ⟨hg, (hasFiniteIntegral_iff_ofReal hn).2 h⟩)
  have hfat := lintegral_liminf_le' (u := l) (f := fun t w => ENNReal.ofReal (G t w))
    (μ := μ) (fun t => (hm t).ennreal_ofReal)
  have heq : (fun w => liminf (fun t => ENNReal.ofReal (G t w)) l) =
      (fun w => ENNReal.ofReal (g w)) :=
    funext fun w => (ENNReal.tendsto_ofReal (hlim w)).liminf_eq
  rw [heq, htop] at hfat
  have ht : Tendsto (fun t => ∫⁻ w, ENNReal.ofReal (G t w) ∂μ) l (𝓝 ∞) :=
    tendsto_of_le_liminf_of_limsup_le hfat le_top
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => le_top)
  filter_upwards [hF] with t h
  have hnn : 0 ≤ᵐ[μ] F t := Eventually.of_forall fun w => (h.2 w).1.trans (h.2 w).2
  rw [ofReal_integral_eq_lintegral_ofReal h.1 hnn]
  exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (h.2 w).2

end BoltzmannBlowup
