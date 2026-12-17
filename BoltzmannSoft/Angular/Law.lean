module

public import BoltzmannSoft.Angular.Isotropy
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Uniform angular estimates for the two velocity shifts

Section 2.1, `eq:shell` (2.2) and `eq:shift` (2.3). For a normalised,
rotation-invariant conditional density, `angularLaw` is the joint distribution of
the incoming and scattered axes. The identity `lintegral_angular_average` and
estimate `lintegral_angular_average_le` reduce equivariant displacements to
independent uniform direction samples. Both results are independent of dimension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannSoft.Isotropy

variable {n : ℕ}
local notation "E" => Space n
local notation "U" => Direction n

/-- A scattering law on an arbitrary Euclidean unit sphere. -/
structure Law (n : ℕ) where
  /-- Uniform distribution of directions. -/
  marginal : Measure (Direction n)
  /-- Normalisation of the uniform law. -/
  probability : IsProbabilityMeasure marginal
  /-- Invariance of the uniform law. -/
  preserving : ∀ R : Space n ≃ₗᵢ[ℝ] Space n, MeasurePreserving (rotateDir R) marginal marginal
  /-- Conditional density of an outgoing direction at a given incoming velocity. -/
  weight : Space n → Direction n → ℝ
  /-- Measurability of this density. -/
  measurable : Measurable (fun z : Space n × Direction n => weight z.1 z.2)
  /-- Unit mass off the velocity diagonal. -/
  unit : ∀ {u : Space n}, u ≠ 0 →
    (∫⁻ σ, ENNReal.ofReal (weight u σ) ∂marginal) = 1
  /-- Simultaneous rotation does not affect the conditional law. -/
  rotate : ∀ (R : Space n ≃ₗᵢ[ℝ] Space n) (u : Space n) (σ : Direction n),
    weight (R u) (rotateDir R σ) = weight u σ

attribute [instance] Law.probability

/-- The joint distribution on two directions used by the shell average. -/
def angularLaw (k : Law n) : Measure (U × U) :=
  (k.marginal.prod k.marginal).withDensity
    (fun z => ENNReal.ofReal (k.weight z.1.val z.2))

private theorem angular_density_measurable (k : Law n) :
    Measurable (fun z : U × U => ENNReal.ofReal (k.weight z.1.val z.2)) :=
  ((k.measurable).comp
    (show Measurable (fun z : U × U => (z.1.val, z.2)) by fun_prop)).ennreal_ofReal

/-- Integral under the joint law written as an iterated integral. -/
theorem angularLaw_lintegral (k : Law n) {f : U × U → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂angularLaw k) =
      ∫⁻ e : U, ∫⁻ σ, ENNReal.ofReal (k.weight e.val σ) * f (e, σ)
        ∂k.marginal ∂k.marginal := by
  have h := angular_density_measurable k
  rw [angularLaw, lintegral_withDensity_eq_lintegral_mul _ h hf,
    lintegral_prod _ (h.mul hf).aemeasurable]
  rfl

/-- The normalisation of b makes this a probability measure. -/
instance angularLaw_probability (k : Law n) : IsProbabilityMeasure (angularLaw k) where
  measure_univ := by
    have he (e : U) : e.val ≠ 0 := by
      apply norm_ne_zero_iff.mp
      have h : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
      exact h.trans_ne one_ne_zero
    rw [← lintegral_one, angularLaw_lintegral k measurable_const]
    simp only [mul_one, k.unit (he _), lintegral_one, measure_univ]

/-- Simultaneous rotations of both axes preserve their joint law.
Independence of the two directions is unnecessary. -/
theorem angularLaw_preserving (k : Law n) (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (Prod.map (rotateDir R) (rotateDir R)) (angularLaw k) (angularLaw k) := by
  have hp := (k.preserving R).prod (k.preserving R)
  refine ⟨hp.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hp.measurable hs, angularLaw, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, ← (hp.restrict_preimage hs).lintegral_comp
      (angular_density_measurable k)]
  exact lintegral_congr fun z => congrArg ENNReal.ofReal
    (k.rotate R z.1.val z.2).symm

private theorem displacement_invariant (k : Law n)
    {δ : U → U → E} (hm : Measurable (Function.uncurry δ))
    (he : ∀ (R : E ≃ₗᵢ[ℝ] E) (e σ : U), δ (rotateDir R e) (rotateDir R σ) = R (δ e σ))
    (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving R ((angularLaw k).map (Function.uncurry δ))
      ((angularLaw k).map (Function.uncurry δ)) := by
  have hp := angularLaw_preserving k R
  refine ⟨R.continuous.measurable, ?_⟩
  rw [Measure.map_map R.continuous.measurable hm]
  have heq : R ∘ Function.uncurry δ =
      Function.uncurry δ ∘ Prod.map (rotateDir R) (rotateDir R) :=
    funext fun z => (he R z.1 z.2).symm
  rw [heq, ← Measure.map_map hm hp.measurable, hp.map_eq]

/-- The precise angular identity. Equivariant displacements can be
resampled at their original length in an independent uniform direction. -/
theorem lintegral_angular_average (k : Law n)
    {F : E → ℝ≥0∞} (hF : Measurable F) {δ : U → U → E}
    (hm : Measurable (Function.uncurry δ))
    (he : ∀ (R : E ≃ₗᵢ[ℝ] E) (e σ : U), δ (rotateDir R e) (rotateDir R σ) = R (δ e σ)) :
    (∫⁻ z : U × U, F (δ z.1 z.2) ∂angularLaw k) =
      ∫⁻ z : U × U, ∫⁻ ω, F (‖δ z.1 z.2‖ • ω.val) ∂k.marginal ∂angularLaw k := by
  have hg : Measurable (fun z : E × U => F (‖z.1‖ • z.2.val)) := hF.comp (by fun_prop)
  have hj : Measurable (fun x : E => ∫⁻ ω, F (‖x‖ • ω.val) ∂k.marginal) :=
    hg.lintegral_prod_right'
  change (∫⁻ z, F (Function.uncurry δ z) ∂angularLaw k) = _
  rw [← lintegral_map hF hm, lintegral_radial_average k.preserving
    (displacement_invariant k hm he) hF, lintegral_map hj hm]
  rfl

/-- In the shell average, any equivariant displacement of length at
most one may be averaged as a random radius times a uniform direction.
In particular this applies to each of (e−σ)/2 and (e+σ)/2. -/
theorem lintegral_angular_average_le (k : Law n)
    {F : E → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞}
    (h : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → (∫⁻ ω : U, F (c • ω.val) ∂k.marginal) ≤ C)
    {δ : U → U → E} (hm : Measurable (Function.uncurry δ))
    (he : ∀ (R : E ≃ₗᵢ[ℝ] E) (e σ : U), δ (rotateDir R e) (rotateDir R σ) = R (δ e σ))
    (hδ : ∀ e σ, ‖δ e σ‖ ≤ 1) :
    (∫⁻ e : U, ∫⁻ σ : U, ENNReal.ofReal (k.weight e.val σ) * F (δ e σ)
      ∂k.marginal ∂k.marginal) ≤ C := by
  have h0 := angularLaw_lintegral k (f := fun z => F (δ z.1 z.2)) (hF.comp hm)
  rw [← h0, lintegral_angular_average k hF hm he]
  calc
    _ ≤ ∫⁻ _z, C ∂angularLaw k := by
      apply lintegral_mono
      intro z
      exact h ‖δ z.1 z.2‖ (norm_nonneg _) (hδ z.1 z.2)
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

end BoltzmannSoft.Isotropy
