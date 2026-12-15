module

public import BoltzmannBlowup.Fluid.LerayAveraging.Projection
public import BoltzmannBlowup.Fluid.LerayAveraging.Fluctuation

/-!
# Uniform spatial translations of square-root fluctuations

For the energy-matched limit in Remark 4 of `sec:conclude`, the
averaging estimate controls all macroscopic modes. A vanishing
projection error then gives the L² translation bound for the entire
fluctuation, locally in space-time with no velocity truncation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging Spectral

variable {e : ℕ → ℝ} {H : ℕ → Gas} {G : Gas} {U R C δ : ℝ}

/-- The velocity projection error, extended by zero outside the time slab. -/
def residual (U : ℝ) (G : Gas) (p : ST × Vel) :=
  restrictTime U G p - projected U G p

/-- A bound on the projection error on the physical slab also holds for
the extended representative on that cylinder. -/
theorem residual_bound (hG : SquareBound volume (restrictTime U G) C)
    (hp : (∫ p, field (fun t x v => G t x v - P (G t x) v) p ^ 2 ∂cylinder U R) ≤ δ) :
    SquareBound (cylinder U R) (residual U G) δ := by
  have hb := reduce (hG.sub (projected_bound hG)) (cylinder_le U R)
  refine ⟨hb.meas, hb.int, le_trans (le_of_eq ?_) hp⟩
  rw [cylinder_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((region_compact U R).measurableSet.prod
    (MeasurableSet.univ (α := Vel)))] with p hp
  have ht := (mem_region.mp hp.1).1
  rw [residual, restrictTime_eq G ht, projected_eq G ht]
  rfl

private theorem large_index (hG : SquareBound volume (restrictTime U G) C)
    (hp : (∫ p, field (fun t x v => G t x v - P (G t x) v) p ^ 2
      ∂cylinder U (R + 1)) ≤ δ / 16)
    {y : Vel} (hy : ‖y‖ ≤ 1)
    (hq : SquareBound (cylinder U R) (translate y (projected U G)) (δ / 4)) :
    SquareBound (cylinder U R) (translate y (restrictTime U G)) δ := by
  have hr := translate_local (residual_bound hG hp) hy
  have he : translate y (restrictTime U G) =
      fun p => translate y (residual U G) p + translate y (projected U G) p := by
    funext p
    unfold translate residual
    ring
  rw [he]
  exact (hr.add hq).widen (by linarith)

/-- On any prescribed finite list of indices, strong continuity suffices. -/
theorem finite_indices (hU : 0 < U) (hδ : 0 < δ) (h : Family e H) (R : ℝ) (N : ℕ) :
    ∀ᶠ y in 𝓝 (0 : Vel), ∀ n < N,
      SquareBound (cylinder U R) (translate y (restrictTime U (H n))) δ := by
  obtain ⟨C, _, hb⟩ := h.energy U hU
  refine (eventually_all_finite (finite_Iio N)).mpr fun n _ => ?_
  filter_upwards [(translate_continuous (hb n).memLp).eventually
    (gt_mem_nhds hδ)] with y hy
  have ht := ((hb n).comp (spatialMap_preserving y)).sub (hb n)
  exact reduce ⟨ht.meas, ht.int, hy.le⟩ (cylinder_le U R)

/-- A vanishing projection error promotes spatial equicontinuity of all
velocity averages to spatial equicontinuity of the gas in L². -/
theorem Family.spatialV (h : Family e H)
    (hp : Vanishes (fun n t x v => H n t x v - P (H n t x) v)) : SpatialV H := by
  intro U R δ hU hR hδ
  obtain ⟨C, _, hb⟩ := h.energy U hU
  obtain ⟨N, hn⟩ := eventually_atTop.1 (hp U (R + 1) (δ / 16) hU
    (by positivity) (by positivity))
  filter_upwards [finite_indices hU hδ h R N, h.projected_spatial hU hR
    (by positivity : 0 < δ / 4), closedBall_mem_nhds (0 : Vel) zero_lt_one] with y hs hq hy n
  have hb' : SquareBound (cylinder U R) (translate y (restrictTime U (H n))) δ := by
    rcases lt_or_ge n N with hlt | hge
    · exact hs n hlt
    exact large_index (hb n) (hn n hge) (by simpa using hy) (hq n)
  have he := (translate_eq U R (H n) y).mono fun _ h => congrArg (· ^ 2) h
  exact ⟨hb'.int.congr he, (integral_congr_ae he).ge.trans hb'.le⟩

end BoltzmannBlowup.Fluid.LerayAveraging
