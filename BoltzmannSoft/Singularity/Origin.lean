module

public import BoltzmannSoft.Spatial.Stencil
public import BoltzmannSoft.Profile.Frequency
public import BoltzmannSoft.Profile.OriginLimits
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The time trace at the origin

The zero characteristic is one of the parallel samples in `eq:profile`.
Along it, the gain is of strictly lower order by `eq:gain`. This proves
both limits in `eq:loss` (1.3), as well as the asymptotic equivalent for the
derivative at the end of §2.5, with its exact coefficient.

Main declarations `origin_trace_asymptotic_of_profile` and `breakdown_of_profile`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft

/-- The two one-sided limits in (1.3), `eq:loss`. -/
def PointwiseBreakdown (k : Kernel) (f : Gas) : Prop :=
  Tendsto (frequency k f) (𝓝[<] 1) atTop ∧
    Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] (1 : ℝ)) atBot

/-- The central power of the radial cutoff, written as in the
asymptotic formula at the end of §2.5. -/
def centralCoefficient (k : Kernel) : ℝ :=
  (1 + widthExponent k) ^ (9 / 10 - 1 : ℝ)

/-- The coefficient is positive for every allowed soft exponent. -/
theorem centralCoefficient_pos (k : Kernel) : 0 < centralCoefficient k :=
  Real.rpow_pos_of_pos (add_pos zero_lt_one (widthExponent_pos k)) _

/-- The zeroth sample is independent of the mesh. -/
theorem axisCoefficient_zero (k : Kernel) (b : ℝ) :
    axisCoefficient k b 0 = centralCoefficient k := by
  have h := (add_pos zero_lt_one (widthExponent_pos k)).le
  rw [axisCoefficient, ite_eq_left rfl, one_div, Real.inv_rpow h, ← Real.rpow_neg h, neg_sub]
  rfl

/-- The time remaining until the focus tends to zero through positive values. -/
theorem tendsto_remaining_time :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
  RadialScale.tendsto_remaining_time

private theorem origin_in_slab {t : ℝ} (ht : t < 1) :
    t ∈ Icc (1 - (1 - t)) (1 - (1 - t) / 2) :=
  ⟨by linarith, by linarith⟩

/-- The exact leading constant of the collision frequency at the origin. -/
theorem UniformFrequencyProfile.origin {k : Kernel} {f : Gas} {d : ℝ}
    (hν : UniformFrequencyProfile k f d) :
    Tendsto (fun t => frequency k f t / profileScale (profileCoefficient d) (1 - t))
      (𝓝[<] (1 : ℝ)) (𝓝 (centralCoefficient k)) := by
  obtain ⟨b, hb, _, hu, _⟩ := exists_derivative_mesh k
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  filter_upwards [tendsto_remaining_time.eventually (hν.rescaled hb hu (half_pos hη)),
    eventually_mem_nhdsWithin] with t h ht
  have hl := h 0 (Nat.zero_le _) t (origin_in_slab ht) 0 (by simp)
  have h0 : EuclideanSpace.single (0 : Fin 3) (0 : ℝ) = 0 := by
    ext i
    simp
  simpa [parallelPoint, h0, loss_origin, axisCoefficient_zero, Real.dist_eq] using
    hl.trans_lt (half_lt_self hη)

/-- The central collision frequency tends to positive infinity. -/
theorem UniformFrequencyProfile.origin_atTop {k : Kernel} {f : Gas} {d : ℝ}
    (hν : UniformFrequencyProfile k f d) (hd : 0 < d) :
    Tendsto (frequency k f) (𝓝[<] 1) atTop :=
  RadialScale.atTop_of_positive_limit (profile_coefficient_pos hd) (centralCoefficient_pos k)
    hν.origin

/-- At zero velocity the gain is negligible on the same logarithmic scale. -/
theorem NegligibleLocalGain.origin {k : Kernel} {f : Gas} {C : ℝ}
    (hg : NegligibleLocalGain k f) (hC : 0 < C) :
    Tendsto (fun t => gain k f f t 0 0 / profileScale C (1 - t))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine RadialScale.gain_limit (g := fun t => gain k f f t 0 0) hC ?_
  intro η hη
  filter_upwards [hg η hη, eventually_mem_nhdsWithin] with τ h hτ
  change 0 < τ at hτ
  exact h (1 - τ) ⟨le_rfl, by linarith only [hτ]⟩ 0 0 (by simp) (by simp)

/-- For zero velocity the material derivative is exactly the ordinary
derivative of the time trace. -/
theorem CharacteristicEquation.origin {k : Kernel} {f : Gas}
    (he : CharacteristicEquation k f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => f s 0 0) (gain k f f t 0 0 - f t 0 0 * frequency k f t) t := by
  simpa only [smul_zero, add_zero, loss_origin] using he t ht 0 0

/-- Exact limit of the normalised time derivative along the zero characteristic. -/
theorem origin_derivative_limit {k : Kernel} {f : Gas} {d : ℝ}
    (hd : 0 < d) (hc : ContinuousAtFocus f) (he : CharacteristicEquation k f)
    (hν : UniformFrequencyProfile k f d) (hg : NegligibleLocalGain k f) :
    Tendsto (fun t => deriv (fun s => f s 0 0) t / profileScale (profileCoefficient d) (1 - t))
      (𝓝[<] (1 : ℝ)) (𝓝 (-(f 1 0 0 * centralCoefficient k))) := by
  have hf : Tendsto (fun t => f t 0 0) (𝓝[<] (1 : ℝ)) (𝓝 (f 1 0 0)) :=
    (hc 0 0).tendsto.comp (show Tendsto (fun t : ℝ => (t, (0 : Vel), (0 : Vel)))
      (𝓝[<] 1) (𝓝 (1, 0, 0)) from
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  exact RadialScale.derivative_limit hf (fun _ ht => he.origin ht) hν.origin
    (hg.origin (profile_coefficient_pos hd))

/-- The time derivative is asymptotic to the negative logarithmic
expression in the final display of §2.5. -/
theorem origin_trace_asymptotic_of_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hd : 0 < d) (hc : ContinuousAtFocus f) (hp : 0 < f 1 0 0)
    (he : CharacteristicEquation k f)
    (hν : UniformFrequencyProfile k f d) (hg : NegligibleLocalGain k f) :
    Tendsto (fun τ : ℝ => deriv (fun s => f s 0 0) (1 - τ) /
      (-(4 * Real.pi * d * f 1 0 0 / (1 - 9 / 10)) * centralCoefficient k *
        Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hn := neg_ne_zero.mpr (mul_pos hp (centralCoefficient_pos k)).ne'
  have h := RadialScale.ratio_limit (C := profileCoefficient d) hn
    (origin_derivative_limit hd hc he hν hg)
  refine h.congr' (Eventually.of_forall fun τ => ?_)
  congr 1
  unfold RadialScale.scale profileCoefficient
  ring

/-- The two conclusions of (1.3) follow from the same profile. -/
theorem breakdown_of_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hd : 0 < d) (hc : ContinuousAtFocus f) (hp : 0 < f 1 0 0)
    (he : CharacteristicEquation k f)
    (hν : UniformFrequencyProfile k f d) (hg : NegligibleLocalGain k f) :
    PointwiseBreakdown k f :=
  ⟨hν.origin_atTop hd, RadialScale.atBot_of_negative_limit (profile_coefficient_pos hd)
    (neg_neg_of_pos (mul_pos hp (centralCoefficient_pos k)))
    (origin_derivative_limit hd hc he hν hg)⟩

/-- There is no continuously differentiable extension of the time trace
across the focus. The extension may differ away from the endpoint. -/
theorem no_C1_trace {k : Kernel} {f : Gas} (h : PointwiseBreakdown k f) :
    ¬ ∃ (u : ℝ → ℝ) (a : ℝ), a < 1 ∧ ContDiff ℝ 1 u ∧
      EqOn u (fun t => f t 0 0) (Ioo a 1) := by
  rintro ⟨u, a, ha, hu, he⟩
  have hcont : Tendsto (deriv u) (𝓝[<] 1) (𝓝 (deriv u 1)) :=
    hu.continuous_deriv_one.continuousWithinAt
  have hl := hcont.eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))
  have hr := h.2.eventually (eventually_le_atBot (deriv u 1 - 1))
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo a 1 := Ioo_mem_nhdsLT ha
  obtain ⟨t, ht, hlt, hle⟩ := (hin.and (hl.and hr)).exists
  have eq : u =ᶠ[𝓝 t] (fun s => f s 0 0) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs => he hs
  exact (not_lt_of_ge hle) (eq.deriv_eq ▸ hlt)

end BoltzmannSoft
