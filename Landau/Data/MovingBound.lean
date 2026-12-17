module

public import Landau.Data.Shear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A moving integrable bound for the shear

Section 4.1, `theo:main`. A family controlled by translates of a
continuous integrable function need not possess one integrable majorant.
For both the H² and weighted L¹ limits we use
`tendsto_zero_of_conserved_bound`. The minimum of the available slack
and the limiting bound is dominated by a fixed function. Ordinary
dominated convergence gives the result since the bound has constant
integral. `tendsto_zero_of_sheared_bound` applies this to a sheared
function plus its limiting shear.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Landau

/-- A nonnegative family tends to zero in integral under pointwise
convergence and an integrable moving majorant with conserved integral. -/
theorem tendsto_zero_of_conserved_bound {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {F G : ι → α → ℝ} {H : α → ℝ}
    (hH : Integrable H μ) (hH₀ : ∀ x, 0 ≤ H x)
    (hG : ∀ᶠ i in l, Integrable (G i) μ ∧ (∫ x, G i x ∂μ) = ∫ x, H x ∂μ)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ ∧ ∀ x, 0 ≤ F i x ∧ F i x ≤ G i x)
    (hGt : ∀ x, Tendsto (fun i => G i x) l (𝓝 (H x)))
    (hFt : ∀ x, Tendsto (fun i => F i x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 0) := by
  let K := fun i x => min (H x) (G i x - F i x)
  have hk : ∀ᶠ i in l, AEStronglyMeasurable (K i) μ ∧ ∀ x, ‖K i x‖ ≤ H x := by
    filter_upwards [hG, hF] with i hi hf
    refine ⟨(hH.aemeasurable.min (hi.1.aemeasurable.sub hf.1.aemeasurable)).aestronglyMeasurable, fun x => ?_⟩
    have h₀ : 0 ≤ K i x := le_min (hH₀ x) (sub_nonneg.mpr (hf.2 x).2)
    rw [Real.norm_of_nonneg h₀]
    exact min_le_left _ _
  have hkt : Tendsto (fun i => ∫ x, K i x ∂μ) l (𝓝 (∫ x, H x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence H (hk.mono fun _ h => h.1)
      (hk.mono fun _ h => Eventually.of_forall h.2) hH (Eventually.of_forall fun x => ?_)
    simpa only [sub_zero, min_self] using
      (tendsto_const_nhds (x := H x)).min ((hGt x).sub (hFt x))
  have ht : Tendsto (fun i => (∫ x, H x ∂μ) - ∫ x, K i x ∂μ) l (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, H x ∂μ)).sub hkt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact hF.mono fun _ hf => integral_nonneg (fun x => (hf.2 x).1)
  filter_upwards [hG, hF, hk] with i hi hf hki
  have hfi := hi.1.mono' hf.1 (Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (hf.2 x).1).trans_le (hf.2 x).2)
  have hki' := hH.mono' hki.1 (Eventually.of_forall hki.2)
  rw [← hi.2, ← integral_sub hi.1 hki']
  exact integral_mono hfi (hi.1.sub hki') (fun x =>
    le_sub_comm.mpr (show K i x ≤ G i x - F i x from min_le_right _ _))

/-- The two freely sheared copies of H, at current and limiting time,
give an admissible moving majorant. -/
theorem tendsto_zero_of_sheared_bound {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Phase → ℝ} {H : Phase → ℝ} {s : ι → ℝ} {r : ℝ}
    (hs : Tendsto s l (𝓝 r)) (hH : Integrable H (volume.prod volume)) (hc : Continuous H)
    (hH₀ : ∀ z, 0 ≤ H z)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (volume.prod volume) ∧
      ∀ z : Phase, 0 ≤ F i z ∧ F i z ≤ H (z.1 + s i • z.2, z.2) + H (z.1 + r • z.2, z.2))
    (ht : ∀ z, Tendsto (fun i => F i z) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, F i z ∂volume.prod volume) l (𝓝 0) := by
  let G := fun (t : ℝ) (z : Phase) => H (z.1 + t • z.2, z.2)
  have hi (t : ℝ) : Integrable (G t) (volume.prod volume) :=
    (measurePreserving_flight_shear t).integrable_comp_of_integrable hH
  refine tendsto_zero_of_conserved_bound (G := fun i z => G (s i) z + G r z)
    ((hi r).add (hi r)) (fun z => add_nonneg (hH₀ _) (hH₀ _)) ?_ hF ?_ ht
  · refine Eventually.of_forall fun i => ⟨(hi _).add (hi _), ?_⟩
    simp only [Pi.add_apply, integral_add (hi _) (hi _)]
    unfold G
    rw [integral_flight_shear, integral_flight_shear]
  · intro z
    have hc' : Continuous (fun t => G t z) :=
      hc.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
    exact ((hc'.tendsto _).comp hs).add_const _

end Landau
