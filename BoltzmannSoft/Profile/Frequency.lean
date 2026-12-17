module

public import BoltzmannSoft.Profile.Dominated
public import Mathlib.Order.Filter.Finite

/-!
# Uniform frequency on the moving slabs

Section 2.5. `uniform_frequency_profile` is the full estimate (2.10), `eq:profile`,
for the nonlinear solution. The integral over the ball of radius two
contributes a bounded error. We prove the limit for every family of
moving samples and then select a violating point at each scale where
the uniform estimate would fail. Here d is the amplitude ε and b is the mesh
exponent denoted by d in the paper.
The angular law and γ are fixed throughout.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft

/-- (2.10) in the paper's normalisation, including the ordinary surface
area integral and all the observing velocities. -/
def UniformFrequencyProfile (k : Kernel) (f : Gas) (d : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / spatialIndex k → ∀ η : ℝ, 0 < η →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |loss k f t (parallelPoint b j τ t v) v / profileScale d τ -
          4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10))| ≤ η

/-- The coefficient of the logarithm after extracting cⱼ^(1−q). -/
def profileCoefficient (d : ℝ) : ℝ :=
  d * (4 * Real.pi / (1 - 9 / 10))

/-- The leading factor is positive, independently of the chosen stencil. -/
theorem profile_coefficient_pos {d : ℝ} (hd : 0 < d) : 0 < profileCoefficient d :=
  mul_pos hd (div_pos (by positivity) (by norm_num))

/-- The frequency on the ball of radius two is uniformly bounded
at all observing velocities of norm at most one. The translated
singularity lies inside a single ball in the relative velocity. -/
theorem interior_frequency_bound {k : Kernel} {f : Gas} {d : ℝ}
    (hf : GasBall k (2 * d) f) (hd : 0 < d) (t : ℝ) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1) :
    ‖∫ w in {w : Vel | 2 < ‖w‖}ᶜ, ‖v - w‖ ^ k.γ * f t x w‖ ≤
      2 * d * ∫ u in Metric.ball (0 : Vel) 4, speed k u :=
  RadialScale.interior_frequency_bound (γ := k.γ) (F := f t x) (speed_integrableOn_ball k 4)
    hd (fun w => (hf.abs_le t x w).trans (mul_le_of_le_one_right
      (by positivity : 0 ≤ 2 * d) (envelope_le_one k _ _ _))) hv

/-- The exact collision frequency on any family of moving samples.
The limit retains the amplitude in the normalising factor. -/
theorem moving_frequency_limit {k : Kernel} {f : Gas} {d b : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => loss k f (t τ) (parallelPoint b j τ (t τ) (v τ)) (v τ) /
      profileScale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let X := fun τ => parallelPoint b j τ (t τ) (v τ)
  refine RadialScale.frequency_limit (γ := k.γ) (speed_integrableOn_ball k 4)
    hd (fun τ => f (t τ) (X τ)) v ?_ ?_ ?_ (exterior_frequency_limit hf hd hb hu j hs)
  · filter_upwards [hs] with _ h
    exact h.2
  · intro τ w
    exact (hf.ball.abs_le (t τ) (X τ) w).trans (mul_le_of_le_one_right
      (by positivity : 0 ≤ 2 * d) (envelope_le_one k _ _ _))
  · filter_upwards [hs.time] with τ ht
    exact hf.ball.loss_integrable ht.2.ne (X τ) (v τ)

/-- The complete uniform estimate (2.10). All samples use the same
slab size, which can depend on b, the amplitude and the fixed kernel. -/
theorem uniform_frequency_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hf : ProfileControl k d f) (hd : 0 < d) : UniformFrequencyProfile k f d := by
  intro b hb hu η hη
  exact RadialScale.uniform_sample_limit (differenceOrder k)
    (fun j τ t v => loss k f t (parallelPoint b j τ t v) v / profileScale d τ)
    (fun j => 4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))
    (fun j _ _ _ hs => moving_frequency_limit hf hd hb hu j hs) hη

/-- Normalising by the entire common factor leaves just the two
stencil coefficients cⱼ^(1−q). -/
theorem UniformFrequencyProfile.rescaled {k : Kernel} {f : Gas} {d : ℝ}
    (h : UniformFrequencyProfile k f d)
    {b η : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |loss k f t (parallelPoint b j τ t v) v /
          profileScale (profileCoefficient d) τ - axisCoefficient k b j| ≤ η := by
  let D := 4 * Real.pi / (1 - 9 / 10)
  have hD : 0 < D := div_pos (by positivity) (by norm_num)
  filter_upwards [h b hb hu (η * D) (mul_pos hη hD)] with τ hτ
  intro j hj t ht v hv
  specialize hτ j hj t ht v hv
  have hL : profileScale (profileCoefficient d) τ = profileScale d τ * D :=
    mul_right_comm d D _
  have hC : 4 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)) =
      axisCoefficient k b j * D := by
    unfold axisCoefficient radialCut D
    split <;> ring
  rw [hC] at hτ
  rw [hL, div_mul_eq_div_div]
  have he := (div_le_iff₀ hD).mpr hτ
  rw [← abs_of_pos hD, ← abs_div, abs_of_pos hD, sub_div, mul_div_cancel_right₀ _ hD.ne'] at he
  exact he

end BoltzmannSoft
