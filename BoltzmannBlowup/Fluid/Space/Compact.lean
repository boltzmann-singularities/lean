module

public import BoltzmannBlowup.Fluid.Space.Cutoff

/-!
# Approximation by compactly supported fields

For the spatial step of `eq:net`, both terms of the X norm can be
approximated by using the same family of cutoffs. This also allows the
Sobolev inequality to be applied without a support condition.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {u : Vel → Vel}

/-- The L⁶ error of the spatial truncation vanishes. -/
theorem spatialCut_six_tendsto (hu : MemX u) :
    Tendsto (fun R => (eLpNorm (spatialCut R • u - u) 6 volume).toReal) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    (outside_tendsto hu.2.1 (by norm_num) (by finiteness))
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact real_eLpNorm_mono (((spatialCut_mem hu hR).sub hu).2.1.aestronglyMeasurable)
    (outside_memLp hu.2.1 R) (spatialCut_error R u)

/-- The derivative term tends to zero in L² by Hölder and the cutoff scaling. -/
theorem spatialCut_two_tendsto (hu : MemX u) (i : Fin 3) :
    Tendsto (fun R => (eLpNorm (spatialDerivative i (spatialCut R • u - u)) 2 volume).toReal)
      atTop (𝓝 0) := by
  have h := (outside_tendsto (hu.2.2 i) (by norm_num) (by finiteness)).add
    ((outside_tendsto hu.2.1 (by norm_num) (by finiteness)).const_mul
      (eLpNorm (cutDerivative 1 i) 3 volume).toReal)
  rw [mul_zero, add_zero] at h
  exact squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg)
    ((eventually_gt_atTop 0).mono fun _ hR => spatialCut_error_deriv_bound hu hR i) h

/-- Convergence of the truncated fields in X. -/
theorem spatialCut_tendsto (hu : MemX u) :
    Tendsto (fun R => xNorm (spatialCut R • u - u)) atTop (𝓝 0) := by
  have h : Tendsto (fun R => gradNorm (spatialCut R • u - u)) atTop
      (𝓝 (∑ _i : Fin 3, (0 : ℝ))) :=
    tendsto_finsetSum _ (fun i _ => spatialCut_two_tendsto hu i)
  simpa only [Finset.sum_const_zero, add_zero, xNorm, gradNorm] using (spatialCut_six_tendsto hu).add h

/-- Existence of compactly supported smooth approximants in the norm used
to match the full current. -/
theorem exists_compact_X (u : Vel → Vel) (hu : MemX u) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g, MemX g ∧ HasCompactSupport g ∧ xNorm (g - u) ≤ δ := by
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop 0).and
    ((spatialCut_tendsto hu).eventually (gt_mem_nhds hδ))).exists
  exact ⟨_, spatialCut_mem hu hR, (spatialCut_compact hR).smul_right, h.le⟩

end BoltzmannBlowup.Fluid
