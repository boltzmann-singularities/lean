module

public import BoltzmannBlowup.Spatial.Application

/-!
# Dependence on the amplitude in (2.10)

For fixed b and γ the multiplicative constant in `eq:difference` may
be chosen before specifying the amplitude d. The starting scale may
depend on d. We use the lower barrier (2.6) for the terminal values
and the same numerical damping bound on the angular integral in (2.9).

Main declaration `quantitative_difference_of_profile`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace BoltzmannBlowup

private theorem quantitative_terminal_and_scale (k : Kernel) :
    ∃ F A : ℝ, 0 < F ∧ 0 < A ∧ ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f → ContinuousAtFocus f →
        (∀ v : Vel, ‖v‖ ≤ 1 → F * d ≤ f 1 0 v) ∧ A * d ≤ profileCoefficient k f d := by
  let μ := (volume : Measure Vel).toSphere
  let : NeZero μ := ⟨(volume : Measure Vel).toSphere_ne_zero⟩
  let E := Real.exp (-(SmallData.lineConstant * (2 * SmallData.threshold)))
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall (0 : Vel) 1).exists_forall_le'
    (profile_contDiff k).continuous.continuousOn (a := 0) (fun v _ => profile_pos k v)
  refine ⟨E * c, μ.real univ * E / (1 - 9 / 10), mul_pos hE hc,
    div_pos (mul_pos measureReal_univ_pos hE) (by norm_num), ?_⟩
  intro d hd hsmall f hf hcont
  have hE' : E ≤ Real.exp (-(SmallData.lineConstant * (2 * d))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (by norm_num [SmallData.lineConstant])))
  constructor
  · intro v hv
    have h := (hf.bounds (t := 1) (by norm_num) 0 v).1
    rw [free_at_one] at h
    rw [mul_right_comm, mul_assoc]
    exact (mul_le_mul hE' (mul_le_mul_of_nonneg_left
      (hmin v (by simpa only [Metric.mem_closedBall, dist_zero_right])) hd.le)
      (mul_pos hd hc).le (Real.exp_pos _).le).trans h
  · have hall := ray_attenuation_bounds hf.1 hcont hf.1.radius_nonneg
    have hi : Integrable (rayAttenuation k f) μ := by
      refine (integrable_const (1:ℝ)).mono' (ray_attenuation_measurable hf.1).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans (hall ω).1)]
      exact (hall ω).2
    have hA : μ.real univ * E ≤ attenuationArea k f := by
      rw [← smul_eq_mul, ← integral_const]
      exact integral_mono (integrable_const _) hi fun ω => hE'.trans (hall ω).1
    rw [mul_comm, profileCoefficient]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA (by norm_num)) hd.le

/-- The coefficient in (2.10) is bounded below by a constant depending
on γ and b times the square of the amplitude. The same constant works for
all small solutions having the indicated frequency profile. -/
theorem quantitative_difference_of_profile (k : Kernel) {b : ℝ} (hb : 0 < b)
    (hu : b < 1 / spatialIndex k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold → ∀ f : Gas,
      IsMildFixedPoint k d f → ContinuousAtFocus f → CharacteristicEquation k f →
      UniformFrequencyProfile k f d →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
          C * d ^ 2 * τ * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ) ≤
            max |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ))|
              |spatialDifference k (fun j => movingSamples f b τ v j (1 - τ / 2))| := by
  obtain ⟨F, A, hF, hA, h⟩ := quantitative_terminal_and_scale k
  let gap := axisCoefficient k b 0 - axisCoefficient k b 1
  have hgap : 0 < gap := sub_pos.mpr (profile_cutoff_gap k hb hu).2.2
  refine ⟨F * A * gap / 8, by positivity, ?_⟩
  intro d hd hsmall f hf hc he hν
  obtain ⟨hmin, hcoef⟩ := h d hd hsmall f hf hc
  have hbnd := logarithmic_stencil_bound hf hd hc he hν hb hu (mul_pos hF hd) hmin
  have hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hbnd, hs, eventually_mem_nhdsWithin] with τ hτ hs' hp
  change 0 < τ at hp
  intro v hv
  have hL : 0 < Real.log (τ⁻¹) := by
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hp hs')
  refine le_trans ?_ (hτ v hv)
  unfold profileScale
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (mul_pos hF hd).le)
      hgap.le) (by norm_num : (0 : ℝ) ≤ 8))
    (Real.rpow_nonneg hL.le (1 - 9 / 10))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh hp.le)
  ring

end BoltzmannBlowup
