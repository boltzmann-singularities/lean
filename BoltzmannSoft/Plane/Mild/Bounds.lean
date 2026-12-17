module

public import BoltzmannSoft.Plane.Mild.Gain
public import BoltzmannSoft.Plane.Mild.Profiles

/-!
# Integrability along each characteristic

Section 2.2, `eq:map` (2.4). On every finite slab the two terms in
the equation are integrable in time along every line for a gas in
the ball. Only the time integral is needed at trajectories meeting
the focusing singularity.

Main declarations `GasBall.loss_line_integrable_on`, `GasBall.gain_line_integrable_on`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- Integrability of the frequency on each full characteristic. -/
theorem GasBall.loss_line_integrable_on (T : ℝ) (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Icc 0 T) :=
  weighted_loss_integrable_on T k hf.1 (hf.bound_on T) t x v

/-- Specialisation of `GasBall.loss_line_integrable_on` to `[0,2]`. -/
theorem GasBall.loss_line_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Icc 0 2) :=
  GasBall.loss_line_integrable_on 2 hf t x v

/-- Integrability of the gain on each full characteristic. -/
theorem GasBall.gain_line_integrable_on (T : ℝ) (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (Icc 0 T) :=
  weighted_gain_integrable_on T k hf.1 hf.1 (hf.bound_on T) (hf.bound_on T) t x v

/-- Specialisation of `GasBall.gain_line_integrable_on` to `[0,2]`. -/
theorem GasBall.gain_line_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (Icc 0 2) :=
  GasBall.gain_line_integrable_on 2 hf t x v

/-- Integrability of the full loss term on each characteristic. -/
theorem GasBall.loss_product_integrable_on (T : ℝ) (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => f s (flight t s x v) v * loss k f s (flight t s x v) v)
      (Icc 0 T) := by
  have hm : Measurable (fun s : ℝ => (s,flight t s x v,v)) := by unfold flight; fun_prop
  have hp := ((show Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) from hf.1).comp hm).mul
    ((BoltzmannSoft.Plane.loss_measurable k hf.1).comp hm)
  refine ((hf.loss_line_integrable_on T t x v).integrable.const_mul R).mono'
    hp.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg _ _ _) (hf.loss_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_right (hf.le_radius _ _ _) (hf.loss_nonneg _ _ _)

/-- Specialisation of `GasBall.loss_product_integrable_on` to `[0,2]`. -/
theorem GasBall.loss_product_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => f s (flight t s x v) v * loss k f s (flight t s x v) v)
      (Icc 0 2) :=
  GasBall.loss_product_integrable_on 2 hf t x v

end BoltzmannSoft.Plane
