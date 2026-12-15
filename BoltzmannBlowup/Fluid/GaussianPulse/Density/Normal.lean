module

public import BoltzmannBlowup.Fluid.GaussianPulse.Scale
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Local smooth convergence of spatial series

For the Gaussian pulse in `eq:pulse` the density terms are not locally finite.
Normal convergence on each ball suffices for their sum and its spatial
derivatives, with bounds that may depend on the ball and the derivative order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → Vel → E}

/-- Smooth terms with summable bounds for each derivative on bounded sets. -/
structure Normal (f : ℕ → Vel → E) : Prop where
  /-- Individual terms are smooth. -/
  smooth : ∀ j, ContDiff ℝ ∞ (f j)
  /-- Closed balls allow summable bounds at every order. -/
  bounds : ∀ (k : ℕ) (R : ℝ), ∃ u : ℕ → ℝ, Summable u ∧
    ∀ j x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (f j) x‖ ≤ u j

omit [CompleteSpace E] in
/-- A geometric bound on sufficiently late terms suffices. -/
theorem normal_of_eventually (hs : ∀ j, ContDiff ℝ ∞ (f j))
    (hb : ∀ (k : ℕ) (R : ℝ), ∀ᶠ j in atTop,
      ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (f j) x‖ ≤ radius j) : Normal f := by
  classical
  refine ⟨hs,fun k R => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb k R)
  have hall (j : ℕ) := (isCompact_closedBall (0:Vel) R).exists_bound_of_continuousOn
    ((hs j).continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  choose v hv using hall
  refine ⟨fun j => if N ≤ j then radius j else v j, ?_, fun j x hx => ?_⟩
  · refine Summable.of_norm_bounded_eventually_nat (summable_sc (by norm_num : (-1:ℝ) < 0)) ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [ite_eq_left hj, Real.norm_eq_abs, abs_of_pos (radius_pos j)]
    exact le_rfl
  · dsimp only
    split
    · exact hN j ‹_› x hx
    · exact hv j x (by rwa [Metric.mem_closedBall,dist_zero_right])

omit [CompleteSpace E] in
/-- The termwise derivatives again converge normally on bounded sets. -/
theorem Normal.derivative (h : Normal f) : Normal (fun j => fderiv ℝ (f j)) := by
  refine ⟨fun j => (contDiff_infty_iff_fderiv.1 (h.smooth j)).2,fun k R => ?_⟩
  obtain ⟨u,hu,hb⟩ := h.bounds (k+1) R
  exact ⟨u,hu,fun j x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb j x hx⟩

/-- Pointwise convergence of a normally convergent series. -/
theorem Normal.summable (h : Normal f) (x : Vel) : Summable (fun j => f j x) := by
  obtain ⟨u,hu,hb⟩ := h.bounds 0 ‖x‖
  exact Summable.of_norm_bounded hu fun j => by simpa using hb j x le_rfl

/-- The spatial derivative of the infinite series is its termwise derivative. -/
theorem Normal.hasFDerivAt (h : Normal f) (x : Vel) :
    HasFDerivAt (fun y => ∑' j, f j y) (∑' j, fderiv ℝ (f j) x) x := by
  let R := ‖x‖ + 1
  have hx : x ∈ Metric.ball (0:Vel) R := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_add_one _
  obtain ⟨u,hu,hb⟩ := h.bounds 1 R
  refine hasFDerivAt_tsum_of_isPreconnected (f' := fun j => fderiv ℝ (f j)) hu
    Metric.isOpen_ball (convex_ball (0:Vel) R).isPreconnected
    (fun j y _ => ((h.smooth j).differentiable (by simp) y).hasFDerivAt)
    (fun j y hy => ?_) hx (h.summable x) hx
  rw [Metric.mem_ball,dist_zero_right] at hy
  simpa using hb j y hy.le

private theorem smooth_finite (h : Normal f) (m : ℕ) :
    ContDiff ℝ m (fun x => ∑' j, f j x) := by
  induction m generalizing E with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (h.hasFDerivAt x).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h.hasFDerivAt x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun x => ∑' j, f j x) = (fun x => ∑' j, fderiv ℝ (f j) x) from
      funext fun x => (h.hasFDerivAt x).fderiv]
    exact ih h.derivative

/-- Local summability at every order gives smoothness of the spatial sum. -/
theorem Normal.contDiff (h : Normal f) : ContDiff ℝ ∞ (fun x => ∑' j, f j x) :=
  contDiff_infty.2 (smooth_finite h)

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
