module

public import Boltzmann.Collision.Scattering

/-!
# Carleman representation for finite scattering

This proves equation `eq:change` (2.1) of §2 under precisely the absolute
integrability needed to split the collision into gain and loss. The
integral in `carleman` keeps the cancellation in the angular integrand.
`integrable_carlemanSlice` gives an integrability statement in the
transformed variables as well as the identity
`scatteringIntegral_eq_carleman`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set

/-- The integrand after azimuthal averaging in the Carleman representation. -/
def carlemanSlice (a : ℝ → ℝ) (g h : Vel → ℝ) (v : Vel) (p : Vel × ℝ) : ℝ :=
  let r := ‖p.1 - v‖
  g p.1 * (stretch p.2 ^ 3 * a (r * stretch p.2) *
    (∫ ω, h (v + (r * p.2) • ω) ∂azimuth (p.1 - v)) - a r * h v)

/-- Identity at each partner and angle, assuming integrability in the azimuth. -/
theorem carlemanSlice_eq {a : ℝ → ℝ} {g h : Vel → ℝ} {v z : Vel} {ρ : ℝ}
    (hi : Integrable (fun ω => gainOut a g h v ((z, ρ), ω)) (azimuth (v - z))) :
    carlemanSlice a g h v (z, ρ) =
      ∫ ω, (gainOut a g h v - lossIn a g h v) ((z, ρ), ω) ∂azimuth (v - z) := by
  have hl : Integrable (fun ω => lossIn a g h v ((z, ρ), ω)) (azimuth (v - z)) :=
    integrable_const (a ‖v - z‖ * (g z * h v))
  simp only [Pi.sub_apply]
  rw [integral_sub hi hl, azimuth_sub v z]
  simp only [carlemanSlice, gainOut, gainJac, gainTest, afterGain, outgoing, lossIn,
    norm_sub_rev v z, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- Collecting the angular integral of `carlemanSlice` recovers `carleman`. -/
theorem carleman_eq_slice (a : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) :
    carleman a μ g h v = ∫ z : Vel, ∫ ρ, carlemanSlice a g h v (z, ρ) ∂μ := by
  simp only [carleman, carlemanSlice, stretch, integral_const_mul]

variable {a : ℝ → ℝ} {g h : Vel → ℝ} {v : Vel} {μ : Measure ℝ} [SFinite μ]

/-- Joint integrability of the transformed, azimuthally averaged integrand. -/
theorem integrable_carlemanSlice (ha : Measurable a) (hg : Measurable g)
    (hh : Measurable h) (hf : FiniteScattering a μ g h v) :
    Integrable (carlemanSlice a g h v) (volume.prod μ) := by
  have hG := hf.integrable_gainOut ha hg hh
  have hL := (hf.integrable_parts ha hg hh).2
  have hM := (measurable_gainOut ha hg hh v).sub (measurable_lossIn ha hg h v)
  have hI := integrable_angularVolume_average (F := gainOut a g h v - lossIn a g h v)
    hM (hG.sub hL)
  apply hI.congr
  filter_upwards [(hG.comp_measurable (measurable_samplePoint v)).prod_right_ae] with p hp
  have hi : Integrable (fun ω => gainOut a g h v (p, ω)) (azimuth (v - p.1)) :=
    (integrable_map_measure
      ((measurable_gainOut ha hg hh v).comp (measurable_prodMk_left (x := p))).aestronglyMeasurable
      (measurable_tangentDir_left _).aemeasurable).mpr hp
  exact (carlemanSlice_eq hi).symm

/-- The Carleman integral is the integral of the transformed joint integrand. -/
theorem carleman_eq_integral (ha : Measurable a) (hg : Measurable g)
    (hh : Measurable h) (hf : FiniteScattering a μ g h v) :
    carleman a μ g h v = ∫ p, (gainOut a g h v - lossIn a g h v) p ∂angularVolume v μ := by
  have hG := hf.integrable_gainOut ha hg hh
  have hL := (hf.integrable_parts ha hg hh).2
  have hM := (measurable_gainOut ha hg hh v).sub (measurable_lossIn ha hg h v)
  rw [carleman_eq_slice,
    integral_angularVolume (F := gainOut a g h v - lossIn a g h v) hM (hG.sub hL)]
  apply integral_congr_ae
  filter_upwards [integrable_angularVolume_ae (measurable_gainOut ha hg hh v) hG] with z hz
  exact integral_congr_ae (hz.mono fun ρ hρ => carlemanSlice_eq hρ)

/-- The gain change of variables and cancellation formula `eq:change` for
arbitrary measurable inputs and finite scattering. -/
theorem scatteringIntegral_eq_carleman (ha : Measurable a) (hg : Measurable g) (hh : Measurable h)
    (hf : FiniteScattering a μ g h v) :
    scatteringIntegral a μ g h v = carleman a μ g h v := by
  obtain ⟨hG, hL⟩ := hf.integrable_parts ha hg hh
  have hG' := hf.integrable_gainOut ha hg hh
  rw [scatteringIntegral_eq_integral ha hg hh hf, carleman_eq_integral ha hg hh hf]
  simp only [Pi.sub_apply, integral_sub hG hL, integral_sub hG' hL]
  exact congrArg (· - ∫ p, lossIn a g h v p ∂angularVolume v μ)
    (integral_change (measurable_gainTest ha hg hh) hG)

end Boltzmann
