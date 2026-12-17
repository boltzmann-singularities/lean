module

public import Boltzmann.Spherical.Kernel

/-!
# Signed angular integration on the sphere

Section 1, `eq:boltz` (1.1). For finite polar mass, a continuous observable
is bounded on the sphere. The nonnegative folding identity therefore
transfers absolute integrability to the original cross section. Applying
the same identity to both signs gives the signed formula.

See `signedIdentity`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {b : ℝ → ℝ} {h : ℝ} {u : Vel}

private theorem continuous_polar (u : Vel) :
    Continuous (fun p : ℝ × Vel => BoltzmannChallenge.direction u p.1 p.2) := by
  unfold BoltzmannChallenge.direction
  fun_prop

private theorem polar_integrable [IsFiniteMeasure (polarMeasure b h)] (hu : u ≠ 0)
    {F : Vel → ℝ} (hF : Continuous F) :
    Integrable (fun p : ℝ × Vel => F (BoltzmannChallenge.direction u p.1 p.2))
      ((polarMeasure b h).prod (azimuth u)) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Vel) 1).exists_bound_of_continuousOn hF.continuousOn
  refine (integrable_const C).mono' (hF.comp (continuous_polar u)).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_azimuth u)] with p hp
  have hframe : (NormedSpace.normalize u, p.2) ∈ frames := by
    refine ⟨NormedSpace.norm_normalize hu, hp.1, ?_⟩
    change ⟪NormedSpace.normalize u, p.2⟫ = 0
    rw [NormedSpace.normalize, real_inner_smul_left, hp.2, mul_zero]
  apply hC
  rw [Metric.mem_sphere, dist_zero_right]
  exact (mixFrame_mem (Real.cos_sq_add_sin_sq p.1) hframe).1

private theorem polar_lintegral (hn : Nonnegative b) (hi : AngularIdentity b h) (hu : u ≠ 0)
    {F : Vel → ℝ} (hF : Measurable F) (he : Function.Even F) :
    (∫⁻ σ : Direction, ENNReal.ofReal (cut b h ⟪NormedSpace.normalize u, σ.val⟫ * F σ.val)
      ∂(volume : Measure Vel).toSphere) =
    ∫⁻ p : ℝ × Vel, ENNReal.ofReal (F (BoltzmannChallenge.direction u p.1 p.2))
      ∂(polarMeasure b h).prod (azimuth u) := by
  have hm : Measurable (fun p : ℝ × Vel => F (BoltzmannChallenge.direction u p.1 p.2)) :=
    hF.comp (continuous_polar u).measurable
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  simp only [ENNReal.ofReal_mul (cut_nonneg hn _ _)]
  exact hi u hu _ hF.ennreal_ofReal (fun z => congrArg ENNReal.ofReal (he z))

/-- For a finite folded law, the integral of any continuous even signed
observable against the original cross section agrees with the iterated
polar and azimuthal integral. -/
theorem signedIdentity {b : ℝ → ℝ} (hb : Measurable b) (hn : Nonnegative b) {h : ℝ}
    [IsFiniteMeasure (polarMeasure b h)] (hi : AngularIdentity b h) : SignedIdentity b h := by
  intro u hu F hF he
  have hp := polar_integrable (b := b) (h := h) hu hF
  have hs : Integrable (fun σ : Direction =>
      cut b h ⟪NormedSpace.normalize u, σ.val⟫ * F σ.val) (volume : Measure Vel).toSphere := by
    refine ⟨((measurable_cut hb h |>.comp (by fun_prop)).mul
      (hF.measurable.comp measurable_subtype_coe)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [norm_mul, Real.norm_of_nonneg (cut_nonneg hn _ _)]
    rw [polar_lintegral hn hi hu hF.measurable.norm (fun z => congrArg norm (he z))]
    exact (hasFiniteIntegral_iff_norm _).mp hp.hasFiniteIntegral
  rw [← integral_prod _ hp, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hs,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hp]
  simp only [← mul_neg]
  rw [polar_lintegral hn hi hu hF.measurable he,
    polar_lintegral hn hi hu (F := fun z => -F z) hF.measurable.neg
      (fun z => congrArg Neg.neg (he z))]

end Boltzmann.Spherical
