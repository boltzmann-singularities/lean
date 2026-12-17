module

public import Landau.Sobolev.Partial
public import Landau.Sobolev.Main
public import Landau.Threshold.Sharp

/-!
# Sharp isotropic Sobolev order of the incoming density

The mixed threshold of Remark 2 (`rem:threshold`) also detects the exact
isotropic Bessel potential regularity of (1.2). We transfer a putative
order σ > 2 bound to the mixed seminorm by applying Plancherel on velocity
sections. The other direction uses the order-two construction
`SmallDatum.sobolev` and inclusion of the Bessel potential spaces.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap

namespace Landau

namespace Sobolev
open Threshold

variable {F : Phase → ℝ} {σ : ℝ}

private theorem spatialMultiplier_le (hσ : 0 ≤ σ) (q : Phase) :
    ‖q.1‖ ^ σ ≤ (1 + ‖WithLp.toLp 2 q‖ ^ 2) ^ (σ / 2) := by
  have hx : ‖q.1‖ ≤ ‖WithLp.toLp 2 q‖ := WithLp.norm_fst_le Vel (WithLp.toLp 2 q)
  have he : (‖q.1‖ ^ 2) ^ (σ / 2) = ‖q.1‖ ^ σ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2 (σ / 2), show ((2:ℕ) : ℝ) * (σ / 2) = σ by
      push_cast
      ring]
  exact he.ge.trans (Real.rpow_le_rpow (sq_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hx 2).trans (le_add_of_nonneg_left zero_le_one))
    (by positivity))

/-- The full transform has a finite L² integral with the spatial weight
alone at every nonnegative isotropic Sobolev order. -/
theorem integrable_phaseHat (hf : Integrable F) (hσ : 0 ≤ σ)
    {u : 𝓢'(HilbertPhase, ℂ)} (hu : ∀ φ : 𝓢(HilbertPhase, ℂ),
      u φ = ∫ x, φ x * complexLift F x) (hs : u.MemSobolev σ 2) :
    Integrable (fun q : Phase => (‖q.1‖ ^ σ * ‖phaseHat F q‖) ^ 2) := by
  have hc : Continuous (𝓕 (complexLift F)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_lift hf)
  have hm : Measurable (phaseHat F) :=
    hc.measurable.comp (WithLp.volume_preserving_toLp Vel Vel).measurable
  have hh := integrable_bessel_fourier_sq (integrable_lift hf) hu hs
  refine ((WithLp.volume_preserving_toLp Vel Vel).integrable_comp_of_integrable hh).mono'
    (((measurable_fst.norm.pow_const σ).mul hm.norm).pow_const (2:ℕ)).aestronglyMeasurable ?_
  refine ae_of_all _ fun q => ?_
  dsimp only [Function.comp_def]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (spatialMultiplier_le hσ q) (norm_nonneg _)) 2

/-- On each admissible spatial frequency, velocity Plancherel removes
the velocity transform while keeping the spatial weight unchanged. -/
theorem spatial_section_identity (σ : ℝ) (hc : Continuous F) (hf : Integrable F)
    (ξ : Vel) (hξ : MemLp (sectionHat F ξ) 2) :
    Integrable (fun v => sobolevDensity σ F (ξ,v)) ∧
      (∫ v, ‖sobolevDensity σ F (ξ,v)‖) =
        ∫ η, (‖ξ‖ ^ σ * ‖phaseHat F (ξ,η)‖) ^ 2 := by
  have h := (integral_fourier_sq (integrable_sectionHat hc hf ξ) hξ).2
  have he (v : Vel) :
      sobolevDensity σ F (ξ,v) = (‖ξ‖ ^ σ) ^ 2 * ‖sectionHat F ξ v‖ ^ 2 :=
    mul_pow _ _ _
  constructor
  · exact (hξ.norm.integrable_sq.const_mul ((‖ξ‖ ^ σ) ^ 2)).congr
      (ae_of_all _ fun v => (he v).symm)
  · simp only [he, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      phaseHat_eq hf, mul_pow, integral_const_mul, h]

/-- For continuous integrable L² fields, isotropic H^σ membership at a
nonnegative order implies the mixed hypothesis in Remark 2. -/
theorem mixed_of_isotropic (hc : Continuous F) (hf : Integrable F)
    (h₂ : Integrable (fun q => F q ^ 2)) (hσ : 0 ≤ σ)
    {u : 𝓢'(HilbertPhase, ℂ)} (hu : ∀ φ : 𝓢(HilbertPhase, ℂ),
      u φ = ∫ x, φ x * complexLift F x) (hs : u.MemSobolev σ 2) :
    Integrable (sobolevDensity σ F) := by
  have h₁ := integrable_phaseHat hf hσ hu hs
  have hm : Measurable (sobolevDensity σ F) :=
    ((measurable_fst.norm.pow_const σ).mul (measurable_spatial_transform hc).norm).pow_const (2:ℕ)
  have hv := sectionHat_memLp hc hf h₂
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, h₁.integral_prod_left.congr ?_⟩
  · filter_upwards [hv] with ξ hξ
    exact (spatial_section_identity σ hc hf ξ hξ).1
  · filter_upwards [hv] with ξ hξ
    exact (spatial_section_identity σ hc hf ξ hξ).2.symm

private theorem integrable_input {ε : ℝ} (hε : 0 < ε) : Integrable (input ε) := by
  have hc : Continuous (input ε) := (datum_analytic ε).continuous
  refine (initial_moments_integrable ε).mono' hc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have hp : 0 < input ε q := datum_pos hε _ _
  rw [Real.norm_of_nonneg hp.le]
  refine le_mul_of_one_le_left hp.le ?_
  rw [bracket_sq]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

end Sobolev

/-- For the exact datum (1.2), membership of its distribution in
Mathlib's isotropic H^σ holds precisely up to and including exponent two. -/
theorem datum_memSobolev_iff {ε : ℝ} (hε : 0 < ε) (σ : ℝ)
    {u : 𝓢'(HilbertPhase, ℂ)} (hu : ∀ φ : 𝓢(HilbertPhase, ℂ),
      u φ = ∫ z, φ z * (datum ε z.ofLp.1 z.ofLp.2 : ℂ)) :
    u.MemSobolev σ 2 ↔ σ ≤ 2 := by
  constructor
  · intro hs
    by_contra! hσ
    have hc : Continuous (Threshold.input ε) := (datum_analytic ε).continuous
    exact Threshold.input_not_higher hε hσ (Sobolev.mixed_of_isotropic hc
      (Sobolev.integrable_input hε) (Threshold.input_square ε)
      (by linarith only [hσ]) hu hs)
  · intro hσ
    obtain ⟨_,_,h⟩ := smallDatum_holds
    obtain ⟨v,hv,_⟩ := (h ε hε).sobolev
    have he : u = v.toDistr := by
      ext φ
      exact (hu φ).trans (hv.apply φ).symm
    rw [he]
    exact v.memSobolev_toDistr.mono hσ

/-- Equivalent formulation using an actual element of the isotropic
Bessel potential space representing the incoming analytic function. -/
theorem datum_sobolev_iff {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    (∃ u : BesselPotentialSpace HilbertPhase ℂ σ 2,
      ∀ φ : 𝓢(HilbertPhase, ℂ), u.toDistr φ =
        ∫ z, φ z * (datum ε z.ofLp.1 z.ofLp.2 : ℂ)) ↔ σ ≤ 2 := by
  constructor
  · rintro ⟨u,hu⟩
    exact (datum_memSobolev_iff hε σ hu).mp u.memSobolev_toDistr
  · intro hσ
    obtain ⟨_,_,h⟩ := smallDatum_holds
    obtain ⟨v,hv,_⟩ := (h ε hε).sobolev
    refine ⟨(v.memSobolev_toDistr.mono hσ).toBesselPotentialSpace, fun φ => ?_⟩
    rw [MemSobolev.toBesselPotentialSpace_toDistr]
    exact hv.apply φ

end Landau
