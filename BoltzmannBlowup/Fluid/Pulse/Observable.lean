module

public import BoltzmannBlowup.Fluid.Pulse.Geometry
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth velocity averages with bounded support

The scaled moments in `sec:inverse` integrate over velocities with norm
at most four. This gives smoothness in space and the derivative formula
without a decay assumption on the spatial averages.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Velocity integral of a packet in normalised variables. -/
def average (f : Vel → Vel → E) (y : Vel) : E := ∫ w, f y w

/-- Spatial derivative of the integrand at fixed normalised velocity. -/
def dy (f : Vel → Vel → E) (y w : Vel) := fderiv ℝ (fun x => f x w) y

/-- An integrand growing no further in normalised speed than the unit annulus cutoff. -/
structure Sample (f : Vel → Vel → E) : Prop where
  /-- Smoothness in both variables. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry f)
  /-- Support inside a fixed compact velocity ball. -/
  bound : ∀ y w, f y w ≠ 0 → ‖w‖ ≤ 4

variable {f : Vel → Vel → E}

/-- At fixed velocity, the integrand is smooth in position. -/
theorem Sample.slice (hf : Sample f) (w : Vel) : ContDiff ℝ ∞ (fun y => f y w) :=
  hf.smooth.comp (show ContDiff ℝ ∞ (fun y : Vel => (y,w)) by fun_prop)

/-- At fixed position, velocity integrability follows from the support bound. -/
theorem Sample.integrable (hf : Sample f) (y : Vel) : Integrable (f y) := by
  have hc : Continuous (f y) := hf.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0:Vel) 4) ?_)
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  exact not_ne_iff.mp fun hn => hw (hf.bound y w hn)

/-- All spatial derivatives have the same support property. -/
theorem Sample.derivative (hf : Sample f) : Sample (dy f) := by
  constructor
  · have h : ContDiff ℝ ∞ (Function.uncurry (fun p : Phase => fun y => f y p.2)) :=
      hf.smooth.comp (show ContDiff ℝ ∞ (fun q : Phase × Vel => (q.2,q.1.2)) by fun_prop)
    exact h.fderiv (n := ∞) contDiff_fst (by simp)
  · intro y w h
    by_contra hw
    have he : (fun x => f x w) = 0 :=
      funext fun x => not_ne_iff.mp fun hn => hw (hf.bound x w hn)
    exact h (by rw [dy, he, fderiv_zero]; rfl)

/-- The velocity integral may be restricted to the fixed ball. -/
theorem Sample.average_eq (hf : Sample f) :
    average f = fun y => ∫ w in Metric.closedBall (0:Vel) 4, f y w := by
  funext y
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw =>
    not_ne_iff.mp fun hn => hw (by rw [Metric.mem_closedBall, dist_zero_right]
                                   exact hf.bound y w hn))).symm

/-- The average is smooth on the entire position space. -/
theorem Sample.average_smooth (hf : Sample f) : ContDiff ℝ ∞ (average f) := by
  rw [hf.average_eq]
  have hk := isCompact_closedBall (0:Vel) 4
  exact hf.smooth.parametric_integral hk (Subset.refl _) hk.measure_ne_top

/-- Differentiation of the average is integration of the spatial derivative. -/
theorem Sample.average_derivative (hf : Sample f) (y : Vel) :
    fderiv ℝ (average f) y = average (dy f) y := by
  rw [hf.average_eq, hf.derivative.average_eq]
  have hk := isCompact_closedBall (0:Vel) 4
  exact (hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := y) (u := univ)
    (f := f) univ_mem hk hk.measure_ne_top (Subset.refl _)
    (hf.smooth.of_le (by simp)).contDiffOn).fderiv

/-- First velocity moment integrand. -/
def weighted (F : Vel → Vel → ℝ) (y w : Vel) : Vel := F y w • w

variable {F : Vel → Vel → ℝ}

/-- Smoothness and velocity support pass to the first moment integrand. -/
theorem Sample.weighted_sample (hf : Sample F) : Sample (weighted F) := by
  refine ⟨?_, fun y w h => hf.bound y w (fun he => h (by rw [Pulse.weighted, he, zero_smul]))⟩
  exact hf.smooth.smul contDiff_snd

/-- Cost of velocity multiplication at a point of the support. -/
theorem weighted_norm (F : Vel → Vel → ℝ) (y w : Vel) :
    ‖weighted F y w‖ = |F y w| * ‖w‖ := by
  rw [weighted, norm_smul, Real.norm_eq_abs]

/-- Cost of velocity multiplication after spatial differentiation. -/
theorem Sample.weighted_derivative (hf : Sample F) (y w : Vel) :
    ‖dy (weighted F) y w‖ ≤ ‖dy F y w‖ * ‖w‖ := by
  rw [dy, dy]
  unfold weighted
  rw [fderiv_smul_const ((hf.slice w).differentiable (by simp) y)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm _ ‖w‖]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

/-- Scaling substitution in three velocity dimensions. -/
theorem integral_scale {r : ℝ} (hr : 0 < r) (g : Vel → E) :
    (∫ w, g (r • w)) = (r^3)⁻¹ • ∫ v, g v := by
  simpa only [show Module.finrank ℝ Vel = 3 by simp [Vel]] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure Vel) g r (hR := hr.le)

/-- Reverse substitution with a positive scale. -/
theorem integral_scale_back {r : ℝ} (hr : 0 < r) (g : Vel → E) :
    (∫ v, g v) = r^3 • ∫ w, g (r • w) := by
  rw [integral_scale hr, smul_inv_smul₀ (by positivity : r^3 ≠ 0)]

end BoltzmannBlowup.Fluid.Pulse
