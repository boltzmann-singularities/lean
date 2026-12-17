module

public import BoltzmannSoft.Plane.Profile.Frequency
public import BoltzmannSoft.Profile.MovingIntegrals

/-!
# Uniform profile on planar moving slabs

Remark 4 (Dimension two) following §2.6. The moving version of
`eq:profile` (2.10) holds for any fixed finite stencil in the plane.
The width uses a = (2−γ)/2 and β = 1/16, and the circle has total
length 2π. As in §2.5 the observer may vary with τ.

Main declarations `moving_frequency_limit` and `uniform_frequency_profile`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannSoft.Plane

open RadialScale (velocity scale AdmissibleSamples)

/-- Observation point on the j-th parallel planar characteristic. -/
def parallelPoint (b : ℝ) (j : ℕ) (τ t : ℝ) (v : Vel) : Vel :=
  RadialScale.parallelPoint (EuclideanSpace.single (0 : Fin 2)) b j τ t v

/-- The central or displaced threshold in (2.10). -/
def radialCut (k : Kernel) (b : ℝ) (j : ℕ) : ℝ :=
  RadialScale.radialCut (widthExponent k) b j

/-- All moving samples have the same leading asymptotic for each
fixed j, including j = 0. The scale is uniform for j ≤ m. -/
def UniformFrequencyProfile (k : Kernel) (f : Gas) (d : ℝ) : Prop :=
  ∀ m : ℕ, ∀ b : ℝ, 0 < b → b < 1 / (1 + 1 / widthExponent k) → ∀ η : ℝ, 0 < η →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ≤ m, ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∀ v : Vel, ‖v‖ ≤ 1 →
        |loss k f t (parallelPoint b j τ t v) v / scale d τ -
          2 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10))| ≤ η

private theorem axis_norm (r : ℝ) :
    ‖EuclideanSpace.single (0 : Fin 2) r‖ = |r| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private theorem cutoff_gap (k : Kernel) {b : ℝ} (hu : b < 1 / (1 + 1 / widthExponent k)) :
    b / widthExponent k < 1 / (1 + widthExponent k) := by
  have ha := widthExponent_pos k
  have he : 0 < 1 + 1 / widthExponent k := by positivity
  have h := mul_lt_mul_of_pos_right ((lt_div_iff₀ he).mp hu) ha
  rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ ha.ne', add_comm _ (1 : ℝ)] at h
  rwa [div_lt_div_iff₀ ha (by positivity), one_mul]

variable {k : Kernel} {d b : ℝ} {f : Gas}

/-- Normalised solution on the displaced rays. The approximation to
free transport removes the correction at every diverging speed. -/
theorem normalised_ray_limit (hf : ProfileControl k d f) (hd : 0 < d)
    (hu : b < 1 / (1 + 1 / widthExponent k)) (j : ℕ) {z : ℝ}
    (hz : 0 < z) (hcross : z ≠ 1 - b) (hcut : z ≠ radialCut k b j)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) (ω : Dir) :
    Tendsto (fun τ => f (t τ) (parallelPoint b j τ (t τ) (v τ)) (velocity z ω.val τ) /
      (d * profile k (velocity z ω.val τ))) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < radialCut k b j then 1 else 0)) := by
  let X := fun τ => parallelPoint b j τ (t τ) (v τ)
  have hcorr := hf.ray_limit hd hz hs.time X ω
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have hfree : Tendsto (fun τ => free k d (t τ) (X τ) (velocity z ω.val τ) /
      (d * profile k (velocity z ω.val τ))) (𝓝[>] (0 : ℝ))
      (𝓝 (if z < radialCut k b j then 1 else 0)) :=
    RadialScale.free_ratio_limit (p := degree k) (W := width k) axis_norm hd
      (widthExponent_pos k) (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (cutoff_gap k hu) j hz hcross hcut hω hs (fun _ => rfl)
  have h := hcorr.add hfree
  rw [zero_add] at h
  refine h.congr (fun τ => ?_)
  rw [← add_div, sub_add_cancel]

/-- Exact coefficient of the logarithmic growth on every moving sample,
with surface factor 2π and exponent 1−q. -/
theorem moving_frequency_limit (hf : ProfileControl k d f) (hd : 0 < d)
    (hb : 0 < b) (hu : b < 1 / (1 + 1 / widthExponent k)) (j : ℕ)
    {t : ℝ → ℝ} {v : ℝ → Vel} (hs : AdmissibleSamples t v) :
    Tendsto (fun τ => loss k f (t τ) (parallelPoint b j τ (t τ) (v τ)) (v τ) /
      scale d τ) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))) := by
  let X := fun τ => parallelPoint b j τ (t τ) (v τ)
  have hi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Integrable (fun w => ‖v τ - w‖ ^ k.γ * f (t τ) (X τ) w) := by
    filter_upwards [hs.time] with τ ht
    exact hf.ball.loss_integrable ht.2.ne (X τ) (v τ)
  refine RadialScale.frequency_limit (γ := k.γ) (speed_integrableOn_ball k 4)
    hd (fun τ => f (t τ) (X τ)) v ?_ ?_ hi ?_
  · filter_upwards [hs] with _ h
    exact h.2
  · intro τ w
    exact (hf.ball.abs_le (t τ) (X τ) w).trans (mul_le_of_le_one_right
      (by positivity : 0 ≤ 2 * d) (envelope_le_one k _ _ _))
  have harea : (volume : Measure Vel).toSphere.real univ = 2 * Real.pi := by
    rw [Measure.real, sphere_area, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hc, hc'⟩ := RadialScale.cut_bounds (widthExponent_pos k) hb (cutoff_gap k hu) j
  rw [← harea]
  refine RadialScale.exterior_frequency_limit (show Module.finrank ℝ Vel - 1 = 1 by simp [Vel])
    (u := 1 - b) (p := degree k) (γ := k.γ) (by norm_num [degree])
    (degree_pos k).le (by linarith only [k.gt_neg_two]) k.nonpos hd hc hc' hs
    (hs.point axis_norm hb j) (fun τ => f (t τ) (X τ))
    ?_ (fun τ => hf.ball.abs_le (t τ) (X τ)) hi ?_
  · intro τ
    exact hf.ball.1.comp (show Measurable (fun w : Vel => (t τ, X τ, w)) by fun_prop)
  · intro z hz hcross hcut ω
    exact normalised_ray_limit hf hd hu j hz hcross hcut hs ω

/-- The planar analogue of the uniform profile (2.10). -/
theorem uniform_frequency_profile (hf : ProfileControl k d f) (hd : 0 < d) :
    UniformFrequencyProfile k f d := by
  intro m b hb hu η hη
  exact RadialScale.uniform_sample_limit m
    (fun j τ t v => loss k f t (parallelPoint b j τ t v) v / scale d τ)
    (fun j => 2 * Real.pi * (radialCut k b j ^ (1 - 9 / 10 : ℝ) / (1 - 9 / 10)))
    (fun j _ _ _ hs => moving_frequency_limit hf hd hb hu j hs) hη

end BoltzmannSoft.Plane
