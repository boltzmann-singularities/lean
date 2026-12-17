module

public import BoltzmannSoft.Singularity.Solution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Left difference quotients at the focusing time

Equation (1.3), `eq:loss`, gives divergence of the derivatives before
time one. For the continuous trace, the mean value theorem transfers
that limit to the backward difference quotients at time one itself.

Main declarations `IsMildFixedPoint.left_slope_atBot` and
`IsMildFixedPoint.not_left_differentiable`.
-/

@[expose] public section

open Filter Set Topology

namespace BoltzmannSoft

variable {k : Kernel} {f : Gas}

/-- All backward difference quotients at the endpoint tend to minus infinity.
The derivative in (1.3) is eventually negative, so differentiability holds
on an entire open interval immediately before the focus. -/
theorem PointwiseBreakdown.left_slope_atBot (h : PointwiseBreakdown k f)
    (hc : ContinuousWithinAt (fun t => f t 0 0) (Iic 1) 1) :
    Tendsto (fun t => (f t 0 0 - f 1 0 0) / (t - 1)) (𝓝[<] (1 : ℝ)) atBot := by
  let u := fun t => f t 0 0
  refine tendsto_atBot.mpr fun M => ?_
  have hb : ∀ᶠ s in 𝓝[<] (1 : ℝ), deriv u s < min M 0 :=
    h.2.eventually (eventually_lt_atBot _)
  obtain ⟨a, ha, hbound⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hb
  have hdiff (s : ℝ) (hs : s ∈ Ioo a 1) : DifferentiableAt ℝ u s :=
    differentiableAt_of_deriv_ne_zero (lt_min_iff.mp (hbound hs)).2.ne
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have hcont : ContinuousOn u (Icc t 1) := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hs'
    · exact hc.mono Icc_subset_Iic_self
    · exact (hdiff s ⟨ht.1.trans_le hs.1, hs'⟩).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope' u ht.2 hcont
    (fun s hs => (hdiff s ⟨ht.1.trans hs.1, hs.2⟩).differentiableWithinAt)
  rw [slope_comm, slope_def_field] at he
  exact he.ge.trans (lt_min_iff.mp (hbound ⟨ht.1.trans hs.1, hs.2⟩)).1.le

/-- No finite left derivative exists at the focus. -/
theorem PointwiseBreakdown.not_left_differentiable (h : PointwiseBreakdown k f) :
    ¬ DifferentiableWithinAt ℝ (fun t => f t 0 0) (Iic 1) 1 := by
  intro hd
  have hl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hd.mono Iio_subset_Iic_self).hasDerivWithinAt
  exact not_tendsto_nhds_of_tendsto_atBot (h.left_slope_atBot hd.continuousWithinAt) _
    (hl.congr fun t => slope_def_field _ _ t)

namespace IsMildFixedPoint

variable {d : ℝ} (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)

include hf hd hs

/-- The constructed solution has an infinite negative left slope at time one. -/
theorem left_slope_atBot :
    Tendsto (fun t => (f t 0 0 - f 1 0 0) / (t - 1)) (𝓝[<] (1 : ℝ)) atBot := by
  apply (hf.breakdown hd hs).left_slope_atBot
  exact (hf.continuousAtFocus hd hs 0 0).tendsto.comp
    ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)

/-- The time trace of the constructed solution fails to be left differentiable. -/
theorem not_left_differentiable :
    ¬ DifferentiableWithinAt ℝ (fun t => f t 0 0) (Iic 1) 1 :=
  (hf.breakdown hd hs).not_left_differentiable

end IsMildFixedPoint

end BoltzmannSoft
