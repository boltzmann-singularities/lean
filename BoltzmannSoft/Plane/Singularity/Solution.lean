module

public import BoltzmannSoft.Plane.Profile.Moving
public import BoltzmannSoft.Plane.Angular.Gain
public import BoltzmannSoft.Plane.Mild.Continuity
public import BoltzmannSoft.Profile.OriginLimits

/-!
# Pointwise singularity in dimension two

Remark 4 (Dimension two) following §2.6 asserts `eq:loss` (1.3) for
−2 < γ < 0. Both limits follow from the exact central frequency
coefficient with area 2π, the negligible gain, and the material
derivative on the characteristic of velocity zero.

Main declarations `IsMildFixedPoint.uniform_frequency_profile`,
`IsMildFixedPoint.origin_trace_asymptotic` and `IsMildFixedPoint.breakdown`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft.Plane

open RadialScale (scale)

/-- The two one-sided limits (1.3) in the plane. -/
def PointwiseBreakdown (k : Kernel) (f : Gas) : Prop :=
  Tendsto (frequency k f) (𝓝[<] 1) atTop ∧
    Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] (1 : ℝ)) atBot

namespace IsMildFixedPoint

variable {k : Kernel} {f : Gas} {d : ℝ} (hf : IsMildFixedPoint k d f)
  (hd : 0 < d) (hs : d ≤ SmallData.threshold k)

include hf hd

/-- The gain on the central characteristic is negligible in units of
the leading logarithmic scale. -/
theorem central_gain_limit :
    Tendsto (fun t => gain k f f t 0 0 / scale d (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine RadialScale.gain_limit (g := fun t => gain k f f t 0 0) hd ?_
  intro η hη
  filter_upwards [gain_small hf.1 hη, eventually_mem_nhdsWithin] with τ h hτ
  change 0 < τ at hτ
  exact h (1 - τ) ⟨le_rfl, by linarith only [hτ]⟩ 0 0 (by simp) (by simp)

include hs

/-- The profile hypotheses are consequences of the nonlinear construction. -/
theorem profile_control : ProfileControl k d f :=
  ⟨hf.1, hf.approx hd hs⟩

/-- The planar analogue of (2.10) for arbitrary finite stencils on
moving slabs and the actual nonlinear solution. -/
theorem uniform_frequency_profile : UniformFrequencyProfile k f d :=
  Plane.uniform_frequency_profile (hf.profile_control hd hs) hd

/-- The exact coefficient of the central collision frequency in the plane. -/
theorem central_frequency_limit :
    Tendsto (fun t => frequency k f t / scale d (1 - t)) (𝓝[<] (1 : ℝ))
      (𝓝 (centralCoefficient k)) :=
  Plane.central_frequency_limit (hf.profile_control hd hs) hd

/-- Exact scaled limit of the derivative on the zero characteristic. -/
theorem central_derivative_limit :
    Tendsto (fun t => deriv (fun s => f s 0 0) t / scale d (1 - t)) (𝓝[<] (1 : ℝ))
      (𝓝 (-(f 1 0 0 * centralCoefficient k))) := by
  have hc : Tendsto (fun t => f t 0 0) (𝓝[<] (1 : ℝ)) (𝓝 (f 1 0 0)) :=
    (hf.continuousAtFocus hd hs 0 0).tendsto.comp
      (show Tendsto (fun t : ℝ => (t, (0 : Vel), (0 : Vel))) (𝓝[<] 1) (𝓝 (1, 0, 0)) from
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  refine RadialScale.derivative_limit hc ?_ (hf.central_frequency_limit hd hs)
    (hf.central_gain_limit hd)
  intro t ht
  simpa only [smul_zero, add_zero, loss_origin] using hf.hasDerivAt hd hs ht 0 0

/-- Planar equivalent of the time derivative with the exact angular factor. -/
theorem origin_trace_asymptotic :
    Tendsto (fun τ : ℝ => deriv (fun s => f s 0 0) (1 - τ) /
      (-(f 1 0 0 * centralCoefficient k) * scale d τ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  RadialScale.ratio_limit
    (neg_ne_zero.mpr (mul_pos (hf.pos hd (by norm_num) 0 0) (centralCoefficient_pos k)).ne')
    (hf.central_derivative_limit hd hs)

/-- The full assertion of (1.3) for planar velocities and positions. -/
theorem breakdown : PointwiseBreakdown k f :=
  ⟨RadialScale.atTop_of_positive_limit hd (centralCoefficient_pos k)
      (hf.central_frequency_limit hd hs),
    RadialScale.atBot_of_negative_limit hd
      (neg_neg_of_pos (mul_pos (hf.pos hd (by norm_num) 0 0) (centralCoefficient_pos k)))
      (hf.central_derivative_limit hd hs)⟩

end IsMildFixedPoint
end BoltzmannSoft.Plane
