module

public import Boltzmann.Collision.Gain

/-!
# Collision measure and integration order

The partner, half-angle tangent and azimuth in `eq:boltz` (1.1) and
`eq:change` form a single measure `angularVolume`. Sampling with
`tangentDir` gives a measurable parametrisation of the varying
circle. `integral_angularVolume` and `lintegral_angularVolume` justify
the nested integrals used in both formulae.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter
open scoped ENNReal

/-- A partner velocity, half-angle tangent and azimuth. -/
abbrev CollisionPoint := (Vel × ℝ) × Vel

/-- Turn the auxiliary ball sample into an azimuth about the relative direction. -/
def samplePoint (v : Vel) (p : CollisionPoint) : CollisionPoint :=
  (p.1, tangentDir (v - p.1.1) p.2)

/-- Joint measurability for each incoming velocity. -/
theorem measurable_samplePoint (v : Vel) : Measurable (samplePoint v) := by
  have h := measurable_tangentDir.comp (show Measurable
    (fun p : CollisionPoint => (v - p.1.1, p.2)) by fun_prop)
  simp only [Function.comp_def, Function.uncurry] at h
  exact measurable_fst.prodMk h

/-- Partner volume times the angle measure times the conditional circle law. -/
def angularVolume (v : Vel) (μ : Measure ℝ) : Measure CollisionPoint :=
  ((volume.prod μ).prod ballLaw).map (samplePoint v)

instance {μ : Measure ℝ} [SFinite μ] (v : Vel) : SFinite (angularVolume v μ) := by
  unfold angularVolume
  infer_instance

variable {μ : Measure ℝ} [SFinite μ] {v : Vel}

/-- Tonelli formula with the partner velocity outermost. -/
theorem lintegral_angularVolume (v : Vel) (μ : Measure ℝ) [SFinite μ]
    {F : CollisionPoint → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂angularVolume v μ) =
      ∫⁻ w : Vel, ∫⁻ ρ, ∫⁻ ω, F ((w, ρ), ω) ∂azimuth (v - w) ∂μ := by
  rw [angularVolume, lintegral_map hF (measurable_samplePoint v),
    lintegral_prod (fun p => F (samplePoint v p)) (hF.comp (measurable_samplePoint v)).aemeasurable,
    lintegral_prod (fun p => ∫⁻ ω, F (samplePoint v (p, ω)) ∂ballLaw)
      (hF.comp (measurable_samplePoint v)).lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun w => lintegral_congr fun ρ => ?_
  have hm : Measurable (fun ω => F ((w, ρ), ω)) := hF.comp measurable_prodMk_left
  rw [azimuth, lintegral_map hm (measurable_tangentDir_left (v - w))]
  rfl

/-- The half-angle may be taken outermost in nonnegative integrals. -/
theorem lintegral_angularVolume_swap (v : Vel) (μ : Measure ℝ) [SFinite μ]
    {F : CollisionPoint → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂angularVolume v μ) =
      ∫⁻ ρ, ∫⁻ w : Vel, ∫⁻ ω, F ((w, ρ), ω) ∂azimuth (v - w) ∂volume ∂μ := by
  rw [lintegral_angularVolume v μ hF]
  apply lintegral_lintegral_swap
  exact (measurable_lintegral_azimuth (e := fun q : Vel × ℝ => v - q.1)
    (F := fun p ω => F (p, ω)) (by fun_prop) hF).aemeasurable

/-- Integrability of the inner azimuthal slices for almost every velocity and angle. -/
theorem integrable_angularVolume_ae {F : CollisionPoint → ℝ}
    (hF : Measurable F) (hi : Integrable F (angularVolume v μ)) :
    ∀ᵐ w : Vel, ∀ᵐ ρ ∂μ, Integrable (fun ω => F ((w, ρ), ω)) (azimuth (v - w)) := by
  have ha := (hi.comp_measurable (measurable_samplePoint v)).prod_right_ae
  refine Measure.ae_ae_of_ae_prod (p := fun p : Vel × ℝ =>
    Integrable (fun ω => F (p, ω)) (azimuth (v - p.1))) ?_
  filter_upwards [ha] with p hp
  exact (integrable_map_measure
    (hF.comp (measurable_prodMk_left (x := p))).aestronglyMeasurable
    (measurable_tangentDir_left _).aemeasurable).mpr hp

/-- Pulling the conditional average back to the fixed ball law. -/
theorem integral_samplePoint (v : Vel) {F : CollisionPoint → ℝ} (hF : Measurable F)
    (p : Vel × ℝ) :
    (∫ y, F (samplePoint v (p, y)) ∂ballLaw) =
      ∫ ω, F (p, ω) ∂azimuth (v - p.1) :=
  (integral_map (measurable_tangentDir_left (v - p.1)).aemeasurable
    (f := fun ω => F (p, ω)) (hF.comp measurable_prodMk_left).aestronglyMeasurable).symm

omit [SFinite μ] in
/-- Integrating in the azimuth preserves integrability of the remaining variables. -/
theorem integrable_angularVolume_average {F : CollisionPoint → ℝ}
    (hF : Measurable F) (hi : Integrable F (angularVolume v μ)) :
    Integrable (fun p : Vel × ℝ => ∫ ω, F (p, ω) ∂azimuth (v - p.1)) (volume.prod μ) := by
  have hm := (hi.comp_measurable (measurable_samplePoint v)).integral_prod_left
  exact hm.congr (ae_of_all _ (integral_samplePoint v hF))

/-- Fubini formula for absolutely integrable collision integrands. -/
theorem integral_angularVolume {F : CollisionPoint → ℝ}
    (hF : Measurable F) (hi : Integrable F (angularVolume v μ)) :
    (∫ p, F p ∂angularVolume v μ) =
      ∫ w : Vel, ∫ ρ, ∫ ω, F ((w, ρ), ω) ∂azimuth (v - w) ∂μ := by
  rw [angularVolume, integral_map (measurable_samplePoint v).aemeasurable
    hF.aestronglyMeasurable, integral_prod (fun p => F (samplePoint v p))
      (hi.comp_measurable (measurable_samplePoint v))]
  simp_rw [integral_samplePoint v hF]
  exact integral_prod _ (integrable_angularVolume_average hF hi)

end Boltzmann
