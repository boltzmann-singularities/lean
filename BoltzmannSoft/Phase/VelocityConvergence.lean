module

public import BoltzmannSoft.Phase.ShellTail
public import BoltzmannSoft.Phase.Continuity
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform convergence in the critical Sobolev norm

Theorem 1 (`theo:main`), end of §2.4. The explicit estimate in
`partial_distance` gives `partial_uniform` for arbitrary finite
subsets of the dyadic radii. The endpoint regularity assertion
`IsMildFixedPoint.sobolev_before_velocity` follows by uniform
convergence on the slab and passage to the half-open interval.
It provides a second proof using the velocity decomposition.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft

variable {k : Kernel} {d S t : ℝ} {f : Gas}

namespace VelocityPartition

/-- The squared distance from a partial sum to the solution in the
Hilbert-space realisation of H^s* is bounded by the remaining mass. -/
theorem partial_distance (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Finset ℕ, ∀ t : Icc (0:ℝ) S,
      dist (phaseSobolevL2 (density_sobolev hf hd hs hS hT t.property))
        (phaseSobolevL2 (partial_sobolev hf hd hs hS hT I t.property)) ^ 2 ≤
      C * remaining f S I := by
  obtain ⟨C,hC,h⟩ := tail_bound hf hd hs hS hT
  refine ⟨C,hC,fun I t => ?_⟩
  have hp := preFocus hf hd hs
  have h₁ : Measurable (density f t) := (physical_smooth hp hT t.property).continuous.measurable
  have h₂ := partial_measurable hp hT t.property I
  have hi := density_integrable hf hd hs hS hT t.property
  have hj := partial_integrable hf hd hs hS hT t.property I
  rw [phaseSobolevL2_dist_sq]
  simp only [phaseGapDensity, ← realPhaseFourier_sub h₁ h₂ hi hj]
  exact (h I t t.property).2

/-- The series of velocity pieces converges uniformly in time in H^s*.
The filter ranges over all finite sets ordered by inclusion. -/
theorem partial_uniform (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    TendstoUniformly
      (fun (I : Finset ℕ) (t : Icc (0:ℝ) S) =>
        phaseSobolevL2 (partial_sobolev hf hd hs hS hT I t.property))
      (fun t => phaseSobolevL2 (density_sobolev hf hd hs hS hT t.property)) atTop := by
  obtain ⟨C,_,h⟩ := partial_distance hf hd hs hS hT
  have hlim := (remaining_tendsto (mass_summable hf hd hs hS hT)).const_mul C
  rw [mul_zero] at hlim
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with I hI
  intro t
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h I t).trans_lt hI)

/-- On a closed initial slab the full density is a uniform limit of
continuous curves into the phase Sobolev space. -/
theorem sobolev_slab (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hS : 0 ≤ S) (hT : S < 1) :
    PhaseContinuousOn (sobolevIndex k) (density f) (Icc 0 S) := by
  apply phaseContinuousOn_iff_continuous.mpr
  exact ⟨fun _ ht => density_sobolev hf hd hs hS hT ht,
    (partial_uniform hf hd hs hS hT).continuous
      (Eventually.of_forall (partial_continuous hf hd hs hS hT)).frequently⟩

end VelocityPartition

/-- Critical H^s* continuity before the focus by the velocity partition
and integration-by-parts proof of §2.4. -/
theorem IsMildFixedPoint.sobolev_before_velocity (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    PhaseContinuousOn (sobolevIndex k) (fun t z => f t z.1 z.2) (Ico 0 1) := by
  apply PhaseContinuousOn.of_Icc
  intro S hT
  by_cases hS : 0 ≤ S
  · exact VelocityPartition.sobolev_slab hf hd hs hS hT
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hS)]
    simp [PhaseContinuousOn]

end BoltzmannSoft
