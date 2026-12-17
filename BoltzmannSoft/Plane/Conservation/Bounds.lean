module

public import BoltzmannSoft.Plane.Mild.Bounds
public import BoltzmannSoft.Plane.Interval

/-!
# Control on full characteristics

We apply the line estimate (2.1), `eq:line`, to the ball of (2.4),
`eq:map`. Compact interval bounds extend to the entire continuation
interval by exhaustion when γ > −1.
This extends the argument to the dimension-two remark.

Main declarations `GasBall.loss_line_bound_solutionTimes` and
`GasBall.gain_line_bound_solutionTimes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Plane

private theorem line_shift (T s t : ℝ) (x v : Vel) :
    flight T s (flight t T x v) v = flight t s x v := by
  unfold flight
  module

variable {k : Kernel} {R : ℝ} {f : Gas}

private theorem GasBall.loss_line_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (solutionTimes k) ∧
    (∫ s in solutionTimes k, loss k f s (flight t s x v) v) ≤ SmallData.lineConstant k * R := by
  refine solutionTimes_integral_of_Icc k (fun s => hf.loss_nonneg s _ _) fun T hT => ?_
  refine ⟨hf.loss_line_integrable_on T t x v, ?_⟩
  have hb := integrated_abs_loss_on T k hf.1 (hf.bound_on T) hf.radius_nonneg
    (le_refl 0) (le_refl T) (flight t T x v) v hT
  simpa only [line_shift, abs_of_nonneg (hf.loss_nonneg _ _ _)] using hb

/-- Integrability of the frequency along the forward characteristic over the full interval. -/
theorem GasBall.loss_line_integrable_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (solutionTimes k) :=
  (hf.loss_line_solutionTimes t x v).1

/-- Uniform bound for the frequency integrated over the forward characteristic. -/
theorem GasBall.loss_line_bound_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    (∫ s in solutionTimes k, loss k f s (flight t s x v) v) ≤ SmallData.lineConstant k * R :=
  (hf.loss_line_solutionTimes t x v).2

private theorem GasBall.gain_line_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (solutionTimes k) ∧
    (∫ s in solutionTimes k, gain k f f s (flight t s x v) v) ≤
      SmallData.lineConstant k * R * R * envelope k t x v := by
  refine solutionTimes_integral_of_Icc k (fun s => hf.gain_nonneg s _ _) fun T hT => ?_
  refine ⟨hf.gain_line_integrable_on T t x v, ?_⟩
  have hb := integrated_abs_gain_on T k hf.1 hf.1 (hf.bound_on T) (hf.bound_on T)
    hf.radius_nonneg hf.radius_nonneg (le_refl 0) (le_refl T) (flight t T x v) v hT
  simpa only [line_shift, abs_of_nonneg (hf.gain_nonneg _ _ _), envelope, focus_on_line] using hb

/-- Integrability of the gain along the forward characteristic over the full interval. -/
theorem GasBall.gain_line_integrable_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (solutionTimes k) :=
  (hf.gain_line_solutionTimes t x v).1

/-- Uniform bound for the gain integrated over the forward characteristic. -/
theorem GasBall.gain_line_bound_solutionTimes (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    (∫ s in solutionTimes k, gain k f f s (flight t s x v) v) ≤
      SmallData.lineConstant k * R * R * envelope k t x v :=
  (hf.gain_line_solutionTimes t x v).2

end BoltzmannSoft.Plane
