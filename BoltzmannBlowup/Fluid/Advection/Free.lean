module

public import BoltzmannBlowup.Fluid.Advection.Gaussian

/-!
# Evolution of the homogeneous temperature field

The Gaussian scale derivative in §2 (`sec:regular`) is evaluated by
integration by parts. This yields the exact coefficient three, and
`heat_integrated` extends the evolution identity to time zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {f : Vel → ℝ} {t : ℝ}

/-- The Laplacian commutes with all spatial words. -/
theorem word_lap (h : ContDiff ℝ ∞ f) (l : List Idx) :
    xDeriv l (lap f) = lap (xDeriv l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change D i (xDeriv l (lap f)) = lap (D i (xDeriv l f))
    rw [ih,Pressure.D_lap (smooth_xDeriv h l)]

/-- The Laplacian is a bounded smooth slice. -/
theorem Slice.laplacian (h : Slice f) : Slice (lap f) where
  smooth := Pressure.smooth_lap h.smooth
  bound l := by
    choose B hB hb using fun i => (((h.word l).coord i).coord i).value
    rw [word_lap h.smooth]
    refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),fun x => ?_⟩
    rw [Pressure.lap,Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i x)

/-- Formula for the spatial Laplacian of a Gaussian average. -/
theorem mean_lap (hf : Slice f) (x : Vel) (a : ℝ) :
    mean a (lap f) x = ∑ i, mean a (D i (D i f)) x := by
  unfold mean
  simp only [Pressure.lap,Finset.sum_apply,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => (mean_control ((hf.coord i).coord i) a).integrable x

/-- Spatial Laplacian commutes with free heat propagation. -/
theorem heat_lap (hf : Slice f) (t : ℝ) : lap (heat t f) = heat t (lap f) := by
  funext x
  unfold heat
  rw [mean_lap hf]
  change (∑ i, D i (D i (heat t f))) x = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (heat_word hf t [i,i]) x

private theorem mean_direction (hf : Slice f) (a : ℝ) (x : Vel) :
    (∫ y : Vel, fderiv ℝ f (x + a • y) y * M y) = a * mean a (lap f) x := by
  have he (y : Vel) : fderiv ℝ f (x + a • y) y * M y =
      ∑ i, D i f (x + a • y) * y i * M y := by
    have h := congrArg (fderiv ℝ f (x + a • y)) (sum_axis y)
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    rw [← Finset.sum_mul,← h]
    exact congrArg (· * M y) (Finset.sum_congr rfl fun i _ => mul_comm ..)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => coord_integrable (hf.coord i) x a i),
    mean_lap hf,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mean_parts (hf.coord i) x a i

/-- Derivative of the free heat average with respect to its standard deviation. -/
theorem mean_derivative (hf : Slice f) (a : ℝ) (x : Vel) :
    HasDerivAt (fun r => mean r f x) (a * mean a (lap f) x) a := by
  obtain ⟨B,hB,hb⟩ := hf.gradient
  have hm (r : ℝ) := (mean_control hf r).integrable x
  have hc : Continuous (fun y : Vel => fderiv ℝ f (x + a • y) y * M y) := by
    have hd := hf.smooth.continuous_fderiv (by simp)
    have := continuous_M
    fun_prop
  rw [← mean_direction hf]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => f (x + r • y) * M y)
    (F' := fun r y => fderiv ℝ f (x + r • y) y * M y)
    univ_mem (.of_forall fun r => (hm r).aestronglyMeasurable) (hm a)
    hc.aestronglyMeasurable (ae_of_all _ fun y r _ => ?_)
    (firstMoment_integrable.const_mul B) (ae_of_all _ fun y r _ => ?_)).2
  · rw [norm_mul,Real.norm_of_nonneg (M_pos _).le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ f _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg y))) (M_pos y).le
  · have hd : HasDerivAt (fun r : ℝ => x + r • y) y r := by
      simpa using ((hasDerivAt_id' r).smul_const y).const_add x
    exact (((hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).mul_const _)

/-- Positive-time heat equation, with diffusivity three. -/
theorem heat_derivative (hf : Slice f) (ht : 0 < t) (x : Vel) :
    HasDerivAt (fun r => heat r f x) (3 * heat t (lap f) x) t := by
  have h : HasDerivAt spread (3 / spread t) t := by
    refine (((hasDerivAt_id' t).const_mul 6).sqrt (by positivity)).congr_deriv ?_
    unfold spread
    ring
  refine ((mean_derivative hf (spread t) x).comp t h).congr_deriv ?_
  have hp : 0 < spread t := Real.sqrt_pos.mpr (by positivity)
  unfold heat
  field_simp

/-- Pointwise continuity in time of the homogeneous solution. -/
theorem heat_time_continuous (hf : Slice f) (x : Vel) :
    Continuous (fun t => heat t f x) := by
  obtain ⟨B,_,hb⟩ := hf.value
  refine continuous_of_dominated (F := fun t y => f (x + spread t • y) * M y)
    (fun t => (heat_integrable hf t x).aestronglyMeasurable)
    (fun t => ae_of_all _ fun y => ?_) (integrable_M.const_mul B)
    (ae_of_all _ fun y => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (M_pos y)]
    exact mul_le_mul_of_nonneg_right (hb _) (M_pos y).le
  · exact (hf.smooth.continuous.comp (continuous_const.add
      (spread_continuous.smul continuous_const))).mul continuous_const

/-- Integrated heat equation, valid also for zero elapsed time. -/
theorem heat_integrated (hf : Slice f) (ht : 0 ≤ t) (x : Vel) :
    heat t f x - f x = ∫ r in Icc 0 t, 3 * heat r (lap f) x := by
  have h := Pressure.integrated (S := t) (heat_time_continuous hf x).continuousOn
    (continuousOn_const.mul (heat_time_continuous hf.laplacian x).continuousOn)
    (fun r hr => heat_derivative hf hr.1 x) ⟨ht,le_rfl⟩
  simpa only [heat_zero,Pi.mul_apply] using h

end BoltzmannBlowup.Fluid.Thermal.Advection
