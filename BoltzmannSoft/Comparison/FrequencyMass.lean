module

public import BoltzmannSoft.Comparison.Data
public import BoltzmannSoft.Mild.Radial

/-!
# The loss frequency is finite almost everywhere under finite mass

The competitor in Theorem 1 (`theo:main`, §2.3) only preserves mass.
The soft speed in (1.1), `eq:be`, is integrable on the unit ball and
bounded outside. Convolution with a finite-mass slice gives a finite
frequency at almost every velocity. We transport this statement to
almost every free line.

Main declarations `frequency_integrable_ae` and
`frequency_integrable_on_lines`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft

/-- Local integrability of the speed and finite mass of the velocity
slice suffice for absolute convergence at almost every velocity. -/
theorem frequency_integrable_ae (k : Kernel) {h : Vel → ℝ} (hi : Integrable h) :
    ∀ᵐ v : Vel, Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * h w) := by
  let K := (Metric.ball (0 : Vel) 1).indicator (speed k)
  have hK : Integrable K :=
    (speed_integrableOn_ball k 1).integrable_indicator measurableSet_ball
  have hp : Integrable (fun z : Vel × Vel => K (z.1 - z.2) * h z.2)
      (volume.prod volume) := by
    simpa only [Function.comp_def, neg_one_smul, ← sub_eq_add_neg] using
      (measurePreserving_flight_shear (-1)).integrable_comp_of_integrable (hK.mul_prod hi)
  have hb (u : Vel) : ‖u‖ ^ k.γ ≤ ‖K u‖ + 1 := by
    have hn : 0 ≤ speed k u := speed_nonneg _ _
    by_cases hu : u ∈ Metric.ball (0 : Vel) 1
    · rw [show K u = speed k u from indicator_of_mem hu _,Real.norm_of_nonneg hn]
      exact le_add_of_nonneg_right zero_le_one
    · have hu' : 1 ≤ ‖u‖ := not_lt.mp (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
      exact (Real.rpow_le_one_of_one_le_of_nonpos hu' k.nonpos).trans
        (le_add_of_nonneg_left (norm_nonneg _))
  filter_upwards [hp.prod_right_ae] with v hv
  refine (hv.norm.add hi.norm).mono'
    (((speed_measurable k).comp (show Measurable (fun w => v - w) by fun_prop)).aemeasurable.mul
      hi.aemeasurable).aestronglyMeasurable ?_
  refine ae_of_all _ fun w => ?_
  change ‖‖v - w‖ ^ k.γ * h w‖ ≤ ‖K (v - w) * h w‖ + ‖h w‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right (hb (v - w)) (norm_nonneg (h w))

/-- On almost every free line the loss frequency exists as an ordinary
velocity integral at almost every time, even where the gas vanishes.
There is no assumption on the frequency in the hypotheses. -/
theorem frequency_integrable_on_lines (k : Kernel) {f : Gas} {T : ℝ} (hm : BorelGas f)
    (hi : ∀ t ∈ Icc 0 T, Integrable (fun z : Vel × Vel => f t z.1 z.2)
      (volume.prod volume)) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t (z.1 + t • z.2) w) := by
  unfold BorelGas at hm
  have hm1 : MeasurableSet {p : (Vel × Vel) × ℝ |
      Integrable (fun w : Vel => ‖p.1.2 - w‖ ^ k.γ * f p.2 (p.1.1 + p.2 • p.1.2) w)} := by
    refine measurableSet_integrable ?_
    unfold Function.uncurry
    exact ((show Measurable (fun p : ((Vel × Vel) × ℝ) × Vel => ‖p.1.1.2 - p.2‖ ^ k.γ)
      by fun_prop).mul (hm.comp (show Measurable
        (fun p : ((Vel × Vel) × ℝ) × Vel =>
          (p.1.2, p.1.1.1 + p.1.2 • p.1.1.2, p.2)) by fun_prop))).stronglyMeasurable
  refine (Measure.ae_ae_comm hm1).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hm2 : MeasurableSet {z : Vel × Vel |
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t z.1 w)} := by
    refine measurableSet_integrable ?_
    unfold Function.uncurry
    exact ((show Measurable (fun p : (Vel × Vel) × Vel => ‖p.1.2 - p.2‖ ^ k.γ)
      by fun_prop).mul (hm.comp (show Measurable
        (fun p : (Vel × Vel) × Vel => (t,p.1.1,p.2)) by fun_prop))).stronglyMeasurable
  exact (measurePreserving_flight_shear t).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hm2).mpr ((hi t ht).prod_right_ae.mono
      fun _ h => frequency_integrable_ae k h))

end BoltzmannSoft
