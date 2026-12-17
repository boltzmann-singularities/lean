module

public import Landau.Conservation.LocalCutoff

/-!
# Uniform disappearance of the spatial flux error

Section 4.1 of Theorem 1 (`theo:main`). In moving coordinates the
absolute flux error from the spatial cut-off is dominated by the tail
of one integrable function. The tail shrinks uniformly over every
closed pre-focusing time slab, without assuming a third velocity moment
in phase space.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau

namespace Conservation

/-- The transport error produced by a spatial cut-off in the tested
phase equation. -/
def cutoffFlux (f : Gas) (p : Invariant) (J t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ (spatialCutoff J) z.1 z.2 * (p.test z.2 * f t z.1 z.2)

/-- A common tail in the moving coordinates for all times in a slab. -/
def cutoffTail (A J : ℝ) : Phase → ℝ :=
  {q : Phase | J ≤ ‖q.1‖ + ‖q.2‖}.indicator
    (fun q => A * (bracket q.2 ^ 2 * bracket q.1 ^ 1 * P q.1 q.2))

/-- The tail is integrable using one power of the moving position and
two powers of velocity. -/
theorem integrable_cutoffTail (A J : ℝ) :
    Integrable (cutoffTail A J) (volume.prod volume) :=
  ((integrable_moving_weight 1).const_mul A).indicator
    (isClosed_le continuous_const (continuous_fst.norm.add continuous_snd.norm)).measurableSet

/-- The integral of the common tail vanishes at infinity. -/
theorem cutoffTail_limit (A : ℝ) :
    Tendsto (fun J => ∫ q, cutoffTail A J q ∂volume.prod volume) atTop (𝓝 0) := by
  have h := ((integrable_moving_weight 1).const_mul A).norm
  have h₀ (q : Phase) : Tendsto (fun J => cutoffTail A J q) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (‖q.1‖ + ‖q.2‖)] with J hJ
    exact (Set.indicator_of_notMem (show q ∉ {z : Phase | J ≤ ‖z.1‖ + ‖z.2‖} from
      not_le.mpr hJ) _).symm
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := fun J q => cutoffTail A J q) (f := fun _ => (0 : ℝ))
    (l := atTop) _ (.of_forall fun J => (integrable_cutoffTail A J).aestronglyMeasurable)
    (by
      refine .of_forall fun J => .of_forall fun q => ?_
      unfold cutoffTail
      by_cases hq : J ≤ ‖q.1‖ + ‖q.2‖
      · rw [Set.indicator_of_mem hq]
      rw [Set.indicator_of_notMem hq, norm_zero]
      exact norm_nonneg _) h (.of_forall h₀)
  simpa only [integral_zero] using hlim

private theorem moving_tail {x v : Vel} {t J : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) (hx : J ≤ ‖x‖) :
    J ≤ ‖x + (1 - t) • v‖ + ‖v‖ := by
  have hh := norm_sub_le (x + (1 - t) • v) ((1 - t) • v)
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)] at hh
  exact hx.trans (hh.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1))))

end Conservation

namespace Controlled

open Conservation

variable {ε T t J : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- A fixed integrable tail after free transport majorises the boundary
flux, uniformly on the closed time slab. -/
theorem cutoffFlux_control (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ J : ℝ, 1 ≤ J → ∀ t ∈ Icc (0:ℝ) T, ∀ z : Phase,
      |cutoffFlux (physical ε g) p J t z| ≤
        cutoffTail A J (z.1 + (1 - t) • z.2,z.2) := by
  obtain ⟨B, hb, hd⟩ := spatialCutoff_transport_bound hT.2
  have he := hg.pos
  have hc := hg.const_pos 0
  refine ⟨B * (ε * C 0), by positivity, fun J hJ t ht z => ?_⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := Icc_subset_Ico_right hT.2 ht
  let y := z.1 + (1 - t) • z.2
  have hy := bracket_pos y
  have hp := P_pos y z.2
  have hf : |physical ε g t z.1 z.2| ≤ ε * C 0 * P y z.2 := by
    rw [physical, abs_mul, abs_of_pos he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.moving_value_le ht' (y,z.2)) he.le
  have h : |cutoffFlux (physical ε g) p J t z| ≤
      B * (ε * C 0) * (bracket z.2 ^ 2 * bracket y ^ 1 * P y z.2) := by
    rw [cutoffFlux, abs_mul, abs_mul]
    exact (mul_le_mul (hd J hJ t ht.2 z.1 z.2)
      (mul_le_mul (p.abs_test_le z.2) hf (abs_nonneg _) (sq_nonneg _))
      (by positivity) (mul_nonneg hb hy.le)).trans_eq (by unfold y; ring)
  unfold cutoffTail
  by_cases hq : J ≤ ‖y‖ + ‖z.2‖
  · rw [Set.indicator_of_mem hq]
    exact h
  have hx : ‖z.1‖ < J := lt_of_not_ge fun h => hq (moving_tail ht' h)
  rw [Set.indicator_of_notMem hq, cutoffFlux,
    spatialCutoff_deriv_zero (zero_lt_one.trans_le hJ) (.inl hx), zero_apply, zero_mul, abs_zero]

/-- Spatial continuity of the flux integrand on every phase slice. -/
theorem continuous_cutoffFlux (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (J : ℝ) :
    Continuous (cutoffFlux (physical ε g) p J t) := by
  have hd := ((spatialCutoff_smooth J).fderiv_right (m := ∞) (by simp)).continuous
  exact ((hd.comp continuous_fst).clm_apply continuous_snd).mul
    ((p.continuous_test.comp continuous_snd).mul (hg.smooth_physical ht).continuous)

/-- Absolute integrability in phase of the flux error from the cut-off. -/
theorem integrable_cutoffFlux (ht : t ∈ Ico (0:ℝ) 1) (p : Invariant) (hJ : 1 ≤ J) :
    Integrable (cutoffFlux (physical ε g) p J t) (volume.prod volume) := by
  obtain ⟨A, _, ha⟩ := hg.cutoffFlux_control ht p
  exact ((measurePreserving_flight_shear (1 - t)).integrable_comp_of_integrable
    (integrable_cutoffTail A J)).mono' (hg.continuous_cutoffFlux ht p J).aestronglyMeasurable
      (.of_forall fun z => ha J hJ t ⟨ht.1,le_rfl⟩ z)

/-- The entire absolute flux error tends to zero uniformly for every
pre-focusing slab. -/
theorem cutoffFlux_abs_tendsto (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) :
    TendstoUniformlyOn
      (fun J t => ∫ z, |cutoffFlux (physical ε g) p J t z| ∂volume.prod volume)
      (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨A, _, ha⟩ := hg.cutoffFlux_control hT p
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [eventually_ge_atTop 1, (cutoffTail_limit A).eventually (gt_mem_nhds hδ)]
    with J hJ hj
  intro t ht
  rw [dist_zero_left]
  have hi := (measurePreserving_flight_shear (1 - t)).integrable_comp_of_integrable
    (integrable_cutoffTail A J)
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hi (.of_forall fun z => ?_)) ?_
  · rw [Real.norm_eq_abs, abs_abs]
    exact ha J hJ t ht z
  · exact (integral_flight_shear (1 - t) (cutoffTail A J)).trans_lt hj

/-- In particular the signed boundary contribution disappears uniformly
in time on the same slab. -/
theorem cutoffFlux_tendsto (hT : T ∈ Ico (0:ℝ) 1) (p : Invariant) :
    TendstoUniformlyOn
      (fun J t => ∫ z, cutoffFlux (physical ε g) p J t z ∂volume.prod volume)
      (fun _ => 0) atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg.cutoffFlux_abs_tendsto hT p) δ hδ]
    with J hJ
  intro t ht
  have h := hJ t ht
  rw [dist_zero_left, Real.norm_eq_abs] at h
  rw [dist_zero_left]
  exact (norm_integral_le_integral_norm _).trans_lt (by
    simp only [Real.norm_eq_abs]
    exact (le_abs_self _).trans_lt h)

end Controlled
end Landau
