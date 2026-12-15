module

public import BoltzmannBlowup.Fluid.LerayAveraging.Annular
public import BoltzmannBlowup.Fluid.LerayAveraging.FluctuationData

/-!
# Strong compactness from the acoustic and spatial estimates

In Remark 4 (`sec:conclude`), choose one annular kernel whose support
is small enough for the uniform spatial estimate. For this fixed
kernel the smoothed discrepancy tends to zero strongly. Removing the
smoothing and then the auxiliary time cutoff gives strong local
space-time convergence of each velocity component.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight
open LerayEntropy.Korn (spatial)

variable {U R : ℝ} {u : ℕ → Field} {v : Field} {e : ℕ → ℝ} {p : ℕ → Scalar}

/-- The squared local L² norm of the discrepancy tends to zero. -/
theorem VelocityData.compact (h : VelocityData U u v)
    (ha : Acoustic e p u) (hg : GradientControl U u) (hR : 0 < R) (i : Fin 3) :
    Tendsto (fun n => ∫ z, discrepancy U (u n) v i z ^ 2 ∂box U R) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := h.difference i
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hδ' : 0 < δ / 8 := by positivity
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.shift_small i hR hδ')
  obtain ⟨k,hk,hm⟩ := hg.kernel (half_pos hr)
  filter_upwards [(hm.strong_box h ha R i).eventually (gt_mem_nhds hδ')] with n hn
  let f := discrepancy U (u n) v i
  have he : SquareBound (box U R) (fun z => spatial k f z - f z) (δ / 8) := by
    refine hk.error (hb n).meas (fun y hy => hs ?_ n)
    rw [mem_ball, dist_zero_right]
    exact hy.trans_lt (half_lt_self hr)
  have hi := hk.kernel.slab_mem (hb n).meas (reduce (hb n) (slab_le U)).memLp
  have hh : SquareBound (box U R) (spatial k f) (δ / 8) :=
    ⟨hk.kernel.meas (hb n).meas,
      hi.integrable_sq.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self), hn.le⟩
  have hz : SquareBound (box U R) f (2*(δ/8+δ/8)) := by
    simpa only [sub_sub_cancel] using hh.sub he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hz.le.trans_lt (by linarith)

/-- Remove time localization without changing the L² convergence or integrability. -/
theorem VelocityData.strong (h : VelocityData U u v)
    (ha : Acoustic e p u) (hg : GradientControl U u) (hR : 0 < R) (i : Fin 3) :
    (∀ n, Integrable (fun z => (fieldComponent (u n) i z - fieldComponent v i z) ^ 2)
        (box U R)) ∧
    Tendsto (fun n => ∫ z, (fieldComponent (u n) i z - fieldComponent v i z) ^ 2
      ∂box U R) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := h.difference i
  have he (n) : (fun z => discrepancy U (u n) v i z ^ 2) =ᵐ[box U R]
      (fun z => (fieldComponent (u n) i z - fieldComponent v i z) ^ 2) := by
    rw [box_eq]
    filter_upwards [ae_restrict_mem (region_compact U R).measurableSet] with z hz
    have ht := (mem_region.mp hz).1
    rw [discrepancy, trim_eq _ _ ht, trim_eq _ _ ht]
    rfl
  have hμ : box U R ≤ volume := by rw [box_eq]; exact Measure.restrict_le_self
  exact ⟨fun n => (reduce (hb n) hμ).int.congr (he n),
    (h.compact ha hg hR i).congr fun n => integral_congr_ae (he n)⟩

end BoltzmannBlowup.Fluid.LerayAveraging
