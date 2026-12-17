module

public import BoltzmannSoft.Singularity.Origin
public import BoltzmannSoft.Data.Focus

/-!
# Divergence of the density at the focus

Section 2.5. The statement following Theorem 1 is a consequence of the loss
divergence in `eq:loss` (1.3). Outside the unit ball the soft speed
is at most one, while inside the ball it is integrable. The density
and frequency integrals are genuine integrals for t < 1. On the
exceptional slice itself, we express the singularity by failure of
integrability, avoiding any choice of value for a divergent integral.

Main declarations `GasBall.density_of_frequency` and `nonintegrable_at_focus_of_lower`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace BoltzmannSoft

/-- The velocity slice has finite density away from time one. -/
theorem GasBall.density_integrable {k : Kernel} {f : Gas} {D t : ℝ}
    (hf : GasBall k D f) (hD : 0 ≤ D) (ht : t ≠ 1) (x : Vel) :
    Integrable (f t x) := by
  have hm : Measurable (f t x) := hf.1.comp
    (show Measurable (fun w : Vel => (t, x, w)) by fun_prop)
  refine ((focus_gaussian_integrable ht x).const_mul D).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact (hf.abs_le ..).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Real.exp_pos _).le (profile_le_one k w)) hD)

/-- A fixed bound for the excess of the central frequency over the
density, independent of the remaining time. -/
theorem GasBall.frequency_le_density_add {k : Kernel} {f : Gas} {D t : ℝ}
    (hf : GasBall k D f) (hD : 0 ≤ D) (ht : t ≠ 1) :
    frequency k f t ≤ density f t 0 + D * ∫ w in Metric.ball (0 : Vel) 1, speed k w := by
  let G := (Metric.ball (0 : Vel) 1).indicator (speed k)
  have hi : Integrable (fun w => speed k w * f t 0 w) := by
    simpa only [speed, zero_sub, norm_neg] using hf.loss_integrable ht 0 0
  have hj : Integrable G :=
    (speed_integrableOn_ball k 1).integrable_indicator measurableSet_ball
  have hm := hf.density_integrable hD ht 0
  refine (integral_mono hi (hm.add (hj.const_mul D)) ?_).trans_eq ?_
  · intro w
    change speed k w * f t 0 w ≤ f t 0 w + D * G w
    by_cases hw : w ∈ Metric.ball (0 : Vel) 1
    · rw [show G w = speed k w from indicator_of_mem hw _, mul_comm]
      exact (mul_le_mul_of_nonneg_right ((hf.2 t 0 w).2.trans
        (mul_le_of_le_one_right hD (envelope_le_one ..))) (speed_nonneg ..)).trans
          (le_add_of_nonneg_left (hf.2 t 0 w).1)
    · rw [show G w = 0 from indicator_of_notMem hw _, mul_zero, add_zero]
      have hw' : 1 ≤ ‖w‖ := not_lt.mp (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
      exact mul_le_of_le_one_left (hf.2 t 0 w).1
        (Real.rpow_le_one_of_one_le_of_nonpos hw' k.nonpos)
  · simp only [Pi.add_apply]
    rw [integral_add hm (hj.const_mul D), integral_const_mul, integral_indicator measurableSet_ball]
    rfl

/-- The density also diverges, as asserted just after Theorem 1. -/
theorem GasBall.density_of_frequency {k : Kernel} {f : Gas} {D : ℝ}
    (hf : GasBall k D f) (hD : 0 ≤ D)
    (h : Tendsto (frequency k f) (𝓝[<] 1) atTop) :
    Tendsto (fun t => density f t 0) (𝓝[<] 1) atTop := by
  let M := D * ∫ w in Metric.ball (0 : Vel) 1, speed k w
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (-M) h)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have he : frequency k f t ≤ density f t 0 + M :=
    hf.frequency_le_density_add hD (ne_of_lt ht)
  linarith only [he]

/-- A positive lower multiple of the focusing profile forces failure
of integrability at t = 1, both with and without the speed weight. -/
theorem nonintegrable_at_focus_of_lower {k : Kernel} {f : Gas} {c : ℝ}
    (hc : 0 < c) (hl : ∀ w : Vel, c * profile k w ≤ f 1 0 w) :
    ¬ Integrable (fun w => speed k w * f 1 0 w) ∧ ¬ Integrable (f 1 0) := by
  have h (w : Vel) : profile k w ≤ c⁻¹ * f 1 0 w :=
    (le_inv_mul_iff₀ hc).mpr (hl w)
  have hm := (profile_contDiff k).continuous.measurable
  constructor
  · intro hi
    apply critical_tail k
    refine (hi.const_mul c⁻¹).mono' ((speed_measurable k).mul hm).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (speed_nonneg ..) (profile_pos ..).le), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h w) (speed_nonneg ..)
  · intro hi
    apply critical_tail k
    have hp : Integrable (profile k) := by
      refine (hi.const_mul c⁻¹).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (profile_pos ..)]
      exact h w
    have hg := speed_mul_integrable k 0 hp (fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (profile_pos ..)]
      exact profile_le_one k w)
    simpa only [speed, zero_sub, norm_neg] using hg

/-- Free transport has divergent central frequency for every d > 0. -/
theorem free_frequency_atTop (k : Kernel) {d : ℝ} (hd : 0 < d) :
    Tendsto (frequency k (free k d)) (𝓝[<] 1) atTop :=
  (uniform_frequency_profile (free_profile_control k hd) hd).origin_atTop hd

end BoltzmannSoft
