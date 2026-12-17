module

public import Boltzmann.Data.Povzner.Gauge

/-!
# Azimuthal averaging in the moment argument

The exact two-sided estimates below retain the mixing deficit, which gives the
sign in §5, `eq:mom` (5.1). The symmetry of the average permits ordering the
particles before applying either bound.

The main declarations are `meanJump`, `integral_fluctuation`, `meanJump_swap` and
`meanJump_bounds`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory
open scoped RealInnerProductSpace

/-- Azimuthal mean of the pair increment at a fixed half-angle tangent. -/
def meanJump (ψ : Vel → ℝ) (v w : Vel) (ρ : ℝ) : ℝ :=
  ∫ ω, jump ψ v w ρ ω ∂azimuth (v - w)

/-- The even moments are continuous observables. -/
theorem continuous_power (n : ℕ) (x : Vel) (τ : ℝ) : Continuous (power n x τ) := by
  unfold power gauge bracket
  fun_prop

/-- Integrability against the azimuthal probability measure follows from
continuity on the compact unit sphere. -/
theorem integrable_azimuth_of_continuous {f : Vel → ℝ} (hf : Continuous f) (e : Vel) :
    Integrable f (azimuth e) := by
  have ha : ∀ᵐ ω ∂azimuth e, ω ∈ Metric.sphere (0 : Vel) 1 := by
    filter_upwards [ae_azimuth e] with ω hω
    simpa only [Metric.mem_sphere, dist_zero_right] using hω.1
  have hi : IntegrableOn f (Metric.sphere (0 : Vel) 1) (azimuth e) :=
    hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at hi

/-- The inner integral in the angular average is absolutely convergent. -/
theorem integrable_jump {ψ : Vel → ℝ} (hψ : Continuous ψ) (v w : Vel) (ρ : ℝ) :
    Integrable (jump ψ v w ρ) (azimuth (v - w)) := by
  apply integrable_azimuth_of_continuous
  unfold jump postV postW scatter
  fun_prop

/-- The azimuthal mean is a measurable function of ρ. -/
theorem measurable_meanJump {ψ : Vel → ℝ} (hψ : Continuous ψ) (v w : Vel) :
    Measurable (meanJump ψ v w) := by
  have hm : Measurable (fun z : ℝ × Vel => jump ψ v w z.1 z.2) := by
    have hψ' := hψ.measurable
    unfold jump postV postW scatter
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := azimuth (v - w))).measurable

/-- The average of any affine function of the fluctuation equals its constant term. -/
theorem integral_fluctuation (x v w : Vel) (τ ρ c d : ℝ) :
    (∫ ω, c + d * fluctuation x v w τ ρ ω ∂azimuth (v - w)) = c := by
  have hf : Continuous (fluctuation x v w τ ρ) := by unfold fluctuation; fun_prop
  have h := (preserve_azimuth_neg (v - w)).integral_comp
    (MeasurableEquiv.neg Vel).measurableEmbedding (fluctuation x v w τ ρ)
  have hz : (∫ ω, fluctuation x v w τ ρ ω ∂azimuth (v - w)) = 0 := by
    simp only [fluctuation, inner_neg_right, mul_neg, integral_neg] at h
    unfold fluctuation
    linarith only [h]
  rw [integral_add (integrable_const _)
    ((integrable_azimuth_of_continuous hf _).const_mul _), integral_const_mul, hz]
  simp

/-- Pair symmetry at the level of the azimuthal mean. -/
theorem meanJump_swap (ψ : Vel → ℝ) (v w : Vel) (ρ : ℝ) :
    meanJump ψ w v ρ = meanJump ψ v w ρ := by
  unfold meanJump
  rw [show w - v = -(v - w) by abel, azimuth_neg,
    ← (preserve_azimuth_neg (v - w)).integral_comp
      (MeasurableEquiv.neg Vel).measurableEmbedding (jump ψ w v ρ)]
  apply integral_congr_ae
  filter_upwards with ω
  have hs : scatter (NormedSpace.normalize (w - v)) ρ (-ω) =
      -scatter (NormedSpace.normalize (v - w)) ρ ω := by
    rw [show w - v = -(v - w) by abel, NormedSpace.normalize_neg]
    simp [scatter, add_comm]
  simp only [jump, hs, postV, postW, norm_sub_rev w v, add_comm w v,
    smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Pair symmetry persists under angular integration. -/
theorem angularJump_swap (μ : Measure ℝ) (ψ : Vel → ℝ) (v w : Vel) :
    angularJump μ ψ w v = angularJump μ ψ v w := by
  change (∫ ρ, meanJump ψ w v ρ ∂μ) = ∫ ρ, meanJump ψ v w ρ ∂μ
  simp only [meanJump_swap ψ v w]

/-- Before averaging, the increment is bounded above and below by
the same linear function of the azimuth plus two constants. -/
theorem jump_bounds (n : ℕ) (x v w ω : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) (hω : ‖ω‖ = 1) (hperp : ⟪v - w, ω⟫ = 0) :
    let a := fraction ρ
    let h := gauge x τ v ^ 2
    let k := gauge x τ w ^ 2
    let b := linearCoeff n a h k * fluctuation x v w τ ρ ω;
    -((n + 2 : ℝ) * a * h ^ (n + 2)) + b ≤ jump (power n x τ) v w ρ ω ∧
    jump (power n x τ) v w ρ ω ≤ a * (1 - a) * h ^ (n + 1) * (gapConst n * k - h) + b := by
  obtain ⟨hv, hw⟩ := gauge_post_sq x v w ω τ ρ hω hperp
  have hv' := (sq_nonneg _).trans_eq hv
  have hw' := (sq_nonneg _).trans_eq hw
  obtain ⟨ha, ha', _⟩ := fraction_bounds ρ
  have hkh := pow_le_pow_left₀ (bracket_pos _).le hvw 2
  simp only [jump, power_eq, hv, hw]
  exact ⟨mixed_increment_ge n ha ha' (sq_nonneg _) hkh hv' hw',
    mixed_increment_le n ha ha' (sq_nonneg _) hkh hv' hw'
      (fluctuation_sq x v w ω τ ρ hω hvw)⟩

/-- Angular sign estimate at each angle after averaging over the azimuth.
The lower estimate will justify integration also for infinite angular laws. -/
theorem meanJump_bounds (n : ℕ) (x v w : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) :
    let a := fraction ρ
    let h := gauge x τ v ^ 2
    let k := gauge x τ w ^ 2;
    -((n + 2 : ℝ) * a * h ^ (n + 2)) ≤ meanJump (power n x τ) v w ρ ∧
    meanJump (power n x τ) v w ρ ≤ a * (1 - a) * h ^ (n + 1) * (gapConst n * k - h) := by
  let a := fraction ρ
  let h := gauge x τ v ^ 2
  let k := gauge x τ w ^ 2
  let d := linearCoeff n a h k
  have hi := integrable_jump (continuous_power n x τ) v w ρ
  have hj (c : ℝ) : Integrable (fun ω => c + d * fluctuation x v w τ ρ ω) (azimuth (v - w)) :=
    integrable_azimuth_of_continuous (by unfold fluctuation; fun_prop) _
  constructor
  · rw [← integral_fluctuation x v w τ ρ (-((n + 2 : ℝ) * a * h ^ (n + 2))) d]
    refine integral_mono_ae (hj _) hi ?_
    filter_upwards [ae_azimuth (v - w)] with ω hω
    exact (jump_bounds n x v w ω τ ρ hvw hω.1 hω.2).1
  · rw [← integral_fluctuation x v w τ ρ
      (a * (1 - a) * h ^ (n + 1) * (gapConst n * k - h)) d]
    refine integral_mono_ae hi (hj _) ?_
    filter_upwards [ae_azimuth (v - w)] with ω hω
    exact (jump_bounds n x v w ω τ ρ hvw hω.1 hω.2).2

end Boltzmann.Povzner
