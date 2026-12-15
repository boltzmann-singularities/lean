module

public import BoltzmannBlowup.Fluid.Global.Slab

/-!
# Uniform integrated bounds for the logarithmic source

Remark 4 (`sec:conclude`). The spatial integral of the local budget can be
bounded on arbitrary balls uniformly in the cap. The resulting bound
on logarithmic derivatives supplies the short-flight estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Averaging

variable {ε U R : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

/-- The time restriction in a box holds almost everywhere. -/
theorem box_times (U R : ℝ) : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

/-- Finiteness of product Lebesgue measure on a space-time box. -/
theorem box_finite (U R : ℝ) : IsFiniteMeasure (box U R) := by
  rw [box_eq]
  exact isFiniteMeasure_restrict.mpr (region_compact U R).measure_lt_top.ne

namespace Approximation

/-- A uniform bound for the total local budget, independent of the
radius of the spatial ball. -/
theorem integrated_budget (h : Approximation ε f a F) (hU : 0 ≤ U) :
    ∃ C > (0:ℝ), ∀ i R,
      Integrable (fun z : ST => budget (a i) (F i z.1 z.2)) (box U R) ∧
      (∫ z, budget (a i) (F i z.1 z.2) ∂box U R) ≤ C := by
  let D := U * entropy f + ε^2 * entropy f
  refine ⟨|D|+1, by positivity,fun i R => ?_⟩
  have he := (integrable_const (μ := volume.restrict (Icc 0 U)) (entropy f))
  have hd := (h.solution i).dissipation_integrable (h.spatial i) hU
  let b (z : ST) := budget (a i) (F i (clamped U z.1) z.2)
  have hh : Integrable b (box U R) ∧
      (∫ z, b z ∂box U R) ≤ ∫ t in Icc 0 U, entropy f + Capped.dissipation (a i) (F i) t := by
    refine Moments.integrate_bounds (h.budget_meas i hU).aestronglyMeasurable
      (fun z => (h.velocity i (clamped_mem hU z.1).1 z.2).budget_nonneg (h.solution i).cap)
      (he.add hd) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change Integrable (fun x => budget (a i) (F i (clamped U t) x)) (BV R) ∧
      (∫ x, budget (a i) (F i (clamped U t) x) ∂BV R) ≤ _
    rw [clamped_eq ht]
    exact h.spatial_budget i ht.1 R
  have eq : b =ᵐ[box U R] (fun z => budget (a i) (F i z.1 z.2)) := by
    filter_upwards [box_times U R] with z hz
    simp only [b,clamped_eq hz]
  refine ⟨hh.1.congr eq,(integral_congr_ae eq.symm).trans_le (hh.2.trans ?_)⟩
  rw [integral_add he hd,setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hU,smul_eq_mul]
  exact (add_le_add (le_refl _) (h.production_bound i hU)).trans
    ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))


/-- Uniform integrated logarithmic source on every finite box. -/
theorem log_bound (h : Approximation ε f a F) (U R : ℝ) (hU : 0 < U) (_hR : 0 < R) :
    ∃ C > (0:ℝ), ∀ i, (∫ z, logBall R (a i) (F i z.1 z.2) ∂box U R) ≤ C := by
  obtain ⟨D,hD,hd⟩ := logBall_le R zero_lt_one
  obtain ⟨K,hK,hk⟩ := h.integrated_budget hU.le
  refine ⟨K + (box U R).real univ * D,by positivity,fun i => ?_⟩
  have hi := (hk i R).1
  let := box_finite U R
  have hj := integrable_const (μ := box U R) D
  refine (integral_mono_of_nonneg ?_ (hi.add hj) ?_).trans ?_
  · filter_upwards [box_times U R] with z hz
    exact integral_nonneg (logCost_nonneg (h.velocity i hz.1 z.2).nonneg _)
  · filter_upwards [box_times U R] with z hz
    simpa only [one_mul,Pi.add_apply] using hd (h.solution i).cap (h.velocity i hz.1 z.2)
  rw [integral_add' hi hj,integral_const,smul_eq_mul]
  exact add_le_add (hk i R).2 le_rfl

end Approximation

end Global

end BoltzmannBlowup.Fluid
