module

public import BoltzmannBlowup.Profile.Dominated
public import Mathlib.Order.Filter.Finite

/-!
# Uniform frequency on the moving slabs

`uniform_frequency_profile` is the full estimate (2.9), `eq:profile`,
for the nonlinear solution. The integral over the closed unit ball
contributes a bounded error. We prove the limit for every family of
moving samples and then select a violating point at each scale where
the uniform estimate would fail. There is no limit in the kernel γ.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannBlowup

/-- (2.9) in the paper's normalisation, including the ordinary surface
area integral and all the observing velocities. -/
def UniformFrequencyProfile (k : Kernel) (f : Gas) (d : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 / spatialIndex k → ∀ η : ℝ, 0 < η →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |loss k f t (parallelPoint b j τ t v) v / profileScale d τ -
          attenuationArea k f * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10))| ≤ η

/-- The coefficient of the logarithm after extracting cⱼ^(1−q). -/
def profileCoefficient (k : Kernel) (f : Gas) (d : ℝ) : ℝ :=
  d * (attenuationArea k f / (1 - 9 / 10))

/-- The leading factor is positive, independently of the chosen stencil. -/
theorem profile_coefficient_pos {k : Kernel} {f : Gas} {d : ℝ}
    (hf : GasBall k (2 * d) f) (hd : 0 < d) (hc : ContinuousAtFocus f) :
    0 < profileCoefficient k f d :=
  mul_pos hd (div_pos (attenuation_area_pos hf hc hf.radius_nonneg) (by norm_num))

private theorem interior_frequency_bound {k : Kernel} {f : Gas} {d : ℝ}
    (hf : GasBall k (2 * d) f) (t : ℝ) (x : Vel) {v : Vel} (hv : ‖v‖ ≤ 1) :
    ‖∫ w in {w : Vel | 1 < ‖w‖}ᶜ, ‖v - w‖ ^ k.γ * f t x w‖ ≤
      4 * d * volume.real (Metric.closedBall (0 : Vel) 1) := by
  have he : {w : Vel | 1 < ‖w‖}ᶜ = Metric.closedBall (0 : Vel) 1 := by
    ext w
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hs : ‖v - w‖ ^ k.γ ≤ 2 :=
    (Real.rpow_le_rpow (norm_nonneg _) (by linarith only [norm_sub_le v w, hv, hw])
      k.nonneg).trans (Real.rpow_le_self_of_one_le (by norm_num) k.le_one)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (hf.nonneg t x w))]
  exact (mul_le_mul hs (hf.le_radius t x w) (hf.nonneg t x w)
    (by norm_num)).trans_eq (by ring)

private theorem interior_frequency_limit {k : Kernel} {f : Gas} {d : ℝ}
    (hf : GasBall k (2 * d) f) (hd : 0 < d) (t : ℝ → ℝ) (X v : ℝ → Vel)
    (hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1) :
    Tendsto (fun τ => (∫ w in {w : Vel | 1 < ‖w‖}ᶜ, ‖v τ - w‖ ^ k.γ * f (t τ) (X τ) w) /
      profileScale d τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hl := profileScale_atTop hd
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (hl.const_div_atTop (4 * d * volume.real (Metric.closedBall (0 : Vel) 1))))
  filter_upwards [hv, hl.eventually (eventually_gt_atTop 0)] with τ hτ hp
  rw [norm_div, Real.norm_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right (interior_frequency_bound hf (t τ) (X τ) hτ) hp.le

/-- The exact collision frequency on any family of moving samples.
The limit retains the amplitude in the normalising factor. -/
theorem moving_frequency_limit {k : Kernel} {f : Gas} {d b : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hg : NegligibleGain k f) (hb : 0 < b) (hu : b < 1 / spatialIndex k) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => loss k f (t τ) (parallelPoint b j τ (t τ) (v τ)) (v τ) /
      profileScale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (attenuationArea k f * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let X := fun τ => parallelPoint b j τ (t τ) (v τ)
  have hv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖v τ‖ ≤ 1 := by
    filter_upwards [hs] with _ h
    exact h.2
  have h := (exterior_frequency_limit hf hd hc hg hb hu j hs).add
    (interior_frequency_limit hf.1 hd t X v hv)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.time] with τ ht
  have hS : MeasurableSet {w : Vel | 1 < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  rw [← add_div]
  exact congrArg (fun r => r / profileScale d τ)
    (integral_add_compl hS (hf.1.loss_integrable ht.2.ne (X τ) (v τ)))

private theorem uniform_sample_limit (m : ℕ) (F : ℕ → ℝ → ℝ → Vel → ℝ) (L : ℕ → ℝ)
    (hl : ∀ j ≤ m, ∀ t : ℝ → ℝ, ∀ v : ℝ → Vel, AdmissibleSamples t v →
      Tendsto (fun τ => F j τ (t τ) (v τ)) (𝓝[>] (0 : ℝ)) (𝓝 (L j))) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ m, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 → |F j τ t v - L j| ≤ η := by
  change ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ∈ Iic m, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 → |F j τ t v - L j| ≤ η
  refine (eventually_all_finite (Set.finite_Iic m)).mpr ?_
  intro j hj
  let P := fun τ t v => |F j τ t v - L j| ≤ η
  have hchoose (τ : ℝ) : ∃ t v, 0 < τ →
      (t ∈ Icc (1 - τ) (1 - τ / 2) ∧ ‖v‖ ≤ 1) ∧
        (P τ t v → ∀ s ∈ Icc (1 - τ) (1 - τ / 2), ∀ w : Vel, ‖w‖ ≤ 1 → P τ s w) := by
    by_cases h : ∀ s ∈ Icc (1 - τ) (1 - τ / 2), ∀ w : Vel, ‖w‖ ≤ 1 → P τ s w
    · exact ⟨1 - τ, 0, fun hτ =>
        ⟨⟨⟨le_rfl, by linarith only [hτ]⟩, by simp⟩, fun _ => h⟩⟩
    · push Not at h
      obtain ⟨s, hs, w, hw, h⟩ := h
      exact ⟨s, w, fun _ => ⟨⟨hs, hw⟩, fun he => (h he).elim⟩⟩
  choose t v h using hchoose
  have hs : AdmissibleSamples t v := by
    filter_upwards [eventually_mem_nhdsWithin] with τ hp
    exact (h τ hp).1
  filter_upwards [Metric.tendsto_nhds.mp (hl j hj t v hs) η hη,
    eventually_mem_nhdsWithin] with τ hτ hp
  rw [Real.dist_eq] at hτ
  exact (h τ hp).2 hτ.le

/-- The complete uniform estimate (2.9). All samples use the same
slab size, which can depend on b, the amplitude and the fixed kernel. -/
theorem uniform_frequency_profile {k : Kernel} {f : Gas} {d : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hc : ContinuousAtFocus f)
    (hg : NegligibleGain k f) : UniformFrequencyProfile k f d := by
  intro b hb hu η hη
  exact uniform_sample_limit (differenceOrder k)
    (fun j τ t v => loss k f t (parallelPoint b j τ t v) v / profileScale d τ)
    (fun j => attenuationArea k f * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))
    (fun j _ _ _ hs => moving_frequency_limit hf hd hc hg hb hu j hs) hη

/-- Normalising by the entire common factor leaves just the two
stencil coefficients cⱼ^(1−q). -/
theorem UniformFrequencyProfile.rescaled {k : Kernel} {f : Gas} {d : ℝ}
    (h : UniformFrequencyProfile k f d) (hA : 0 < attenuationArea k f)
    {b η : ℝ} (hb : 0 < b) (hu : b < 1 / spatialIndex k) (hη : 0 < η) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ differenceOrder k, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |loss k f t (parallelPoint b j τ t v) v /
          profileScale (profileCoefficient k f d) τ - axisCoefficient k b j| ≤ η := by
  let D := attenuationArea k f / (1 - 9 / 10)
  have hD : 0 < D := div_pos hA (by norm_num)
  filter_upwards [h b hb hu (η * D) (mul_pos hη hD)] with τ hτ
  intro j hj t ht v hv
  specialize hτ j hj t ht v hv
  have hL : profileScale (profileCoefficient k f d) τ = profileScale d τ * D :=
    mul_right_comm d D _
  have hC : attenuationArea k f * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)) =
      axisCoefficient k b j * D := by
    unfold axisCoefficient radialCut D
    split <;> ring
  rw [hC] at hτ
  rw [hL, div_mul_eq_div_div]
  have he := (div_le_iff₀ hD).mpr hτ
  rw [← abs_of_pos hD, ← abs_div, abs_of_pos hD, sub_div, mul_div_cancel_right₀ _ hD.ne'] at he
  exact he

/-- The zero-velocity specialisation used for the classical derivative. -/
theorem UniformFrequencyProfile.axis {k : Kernel} {f : Gas} {d : ℝ}
    (h : UniformFrequencyProfile k f d) (hA : 0 < attenuationArea k f) :
    AxisFrequencyProfile k f (profileCoefficient k f d) := by
  intro b hb hu η hη
  filter_upwards [h.rescaled hA hb hu hη] with τ hτ
  intro t ht j hj
  simpa only [loss, frequency, speed, axisShift, parallelPoint, smul_zero, add_zero,
    zero_add, zero_sub, norm_neg] using hτ j hj t ht 0 (by simp)

end BoltzmannBlowup
