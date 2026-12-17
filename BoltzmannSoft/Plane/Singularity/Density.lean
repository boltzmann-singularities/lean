module

public import BoltzmannSoft.Plane.Singularity.Solution

/-!
# Divergence of the planar density at the focus

The density conclusion following Theorem 1 extends to the plane by the
loss divergence in (1.3), `eq:loss`. The soft speed is integrable on the
unit ball and bounded outside. At time one we prove failure of
integrability, by using (2.5), `eq:approx`, to compare earlier values
with the velocity profile at the focus.

Main declarations `IsMildFixedPoint.density_atTop` and
`IsMildFixedPoint.nonintegrable_at_focus`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.Plane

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

/-- The density also diverges, also in the dimension-two remark. -/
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

private theorem nonintegrable_of_moment {k : Kernel} {f : Gas} {D c : ℝ}
    (hf : GasBall k D f) (hc : 0 < c) (hl : ∀ w : Vel, c * profile k w ≤ f 1 0 w)
    (W : Vel → ℝ) (hW : ∀ w, 0 ≤ W w)
    (h : Tendsto (fun t => ∫ w, W w * f t 0 w) (𝓝[<] 1) atTop) :
    ¬ Integrable (fun w => W w * f 1 0 w) := by
  intro hi
  let K := D * c⁻¹
  have hj := hi.const_mul K
  obtain ⟨t,ht⟩ := (h.eventually (eventually_gt_atTop
    (∫ w, K * (W w * f 1 0 w)))).exists
  refine (not_lt_of_ge (integral_mono_of_nonneg
    (ae_of_all _ (fun w => mul_nonneg (hW w) (hf.nonneg t 0 w))) hj ?_)) ht
  refine ae_of_all _ fun w => ?_
  change W w * f t 0 w ≤ K * (W w * f 1 0 w)
  rw [mul_left_comm K]
  refine mul_le_mul_of_nonneg_left ((hf.le t 0 w).trans ?_) (hW w)
  unfold K
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hf.radius_nonneg
  exact (mul_le_of_le_one_right (profile_pos k w).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans
      ((le_inv_mul_iff₀ hc).mpr (hl w))

/-- At the focus neither velocity integral is finite. This conclusion
uses the lower bound in (2.5) and the frequency limit in (1.3),
without assigning a real value to either divergent integral. -/
theorem GasBall.nonintegrable_at_focus_of_frequency {k : Kernel} {f : Gas} {D c : ℝ}
    (hf : GasBall k D f) (hc : 0 < c) (hl : ∀ w : Vel, c * profile k w ≤ f 1 0 w)
    (h : Tendsto (frequency k f) (𝓝[<] 1) atTop) :
    ¬ Integrable (fun w => speed k w * f 1 0 w) ∧ ¬ Integrable (f 1 0) := by
  refine ⟨nonintegrable_of_moment hf hc hl (speed k) (speed_nonneg k) h,?_⟩
  have hd := hf.density_of_frequency hf.radius_nonneg h
  have hn := nonintegrable_of_moment hf hc hl (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [one_mul, density] using hd)
  simpa only [one_mul] using hn

/-- The central density of the planar solution diverges as time
approaches the focus from below. -/
theorem IsMildFixedPoint.density_atTop {k : Kernel} {f : Gas} {d : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    Tendsto (fun t => density f t 0) (𝓝[<] 1) atTop :=
  hf.1.density_of_frequency hf.1.radius_nonneg (hf.breakdown hd hs).1

/-- Neither frequency nor density has a finite velocity integral at
the planar focus, even though the solution is continuous there. -/
theorem IsMildFixedPoint.nonintegrable_at_focus {k : Kernel} {f : Gas} {d : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    ¬ Integrable (fun w => speed k w * f 1 0 w) ∧ ¬ Integrable (f 1 0) := by
  refine hf.1.nonintegrable_at_focus_of_frequency
    (c := Real.exp (-(SmallData.lineConstant k * (2 * d))) * d) (by positivity) ?_
    (hf.breakdown hd hs).1
  intro w
  simpa only [free_at_one, mul_assoc] using
    (hf.bounds_global zero_le_one 0 w (inTime_one k)).1

end BoltzmannSoft.Plane
