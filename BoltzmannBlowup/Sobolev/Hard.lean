module

public import BoltzmannBlowup.Sobolev.Blowup

/-!
# Arbitrarily small H⁹ data for hard spheres in Remark 2

The datum `eq:datum` (1.2) is exactly linear in its amplitude. We verify
the scaling of the Fourier integral defining the full phase norm and use
the unlocalised part of `eq:sobolev` (1.4) at order six.

Main declarations `phase_sobolev_scale`, `hard_small_datum` and `hard_mixed_blowup`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform

namespace BoltzmannBlowup

/-- The H^s norm of an integrable phase density of finite H^s energy. -/
def phaseSobolevNorm (s : ℝ) (g : Vel × Vel → ℝ) : ℝ :=
  Real.sqrt (∫ p, phaseWeight s p * ‖phaseFourier (fun z => (g z : ℂ)) p‖ ^ 2
    ∂volume.prod volume)

private theorem phaseFourier_scale (g : Vel × Vel → ℝ) (d : ℝ) (p : Vel × Vel) :
    phaseFourier (fun z => ((d * g z : ℝ) : ℂ)) p =
      (d : ℂ) * phaseFourier (fun z => (g z : ℂ)) p := by
  have hs (f : Vel → ℂ) (ξ : Vel) :
      𝓕 (fun x => (d : ℂ) * f x) ξ = (d : ℂ) * 𝓕 f ξ :=
    congrFun (VectorFourier.fourierIntegral_const_smul fourierChar volume
      (innerₗ Vel) f (d : ℂ)) ξ
  simp only [phaseFourier, spatialTransform, Complex.ofReal_mul]
  have he (v : Vel) : 𝓕 (fun x => (d : ℂ) * (g (x, v) : ℂ)) p.1 =
      (d : ℂ) * 𝓕 (fun x => (g (x, v) : ℂ)) p.1 := hs _ _
  simp only [he]
  exact hs _ _

private theorem phase_energy_scale (s : ℝ) (g : Vel × Vel → ℝ) (d : ℝ) (p : Vel × Vel) :
    phaseWeight s p * ‖phaseFourier (fun z => ((d * g z : ℝ) : ℂ)) p‖ ^ 2 =
      d ^ 2 * (phaseWeight s p * ‖phaseFourier (fun z => (g z : ℂ)) p‖ ^ 2) := by
  rw [phaseFourier_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Sobolev membership and norm scale exactly with the amplitude. -/
theorem phase_sobolev_scale {s : ℝ} {g : Vel × Vel → ℝ} (hg : IntegrablePhaseSobolev s g)
    {d : ℝ} (hd : 0 ≤ d) :
    IntegrablePhaseSobolev s (fun p => d * g p) ∧
      phaseSobolevNorm s (fun p => d * g p) = d * phaseSobolevNorm s g := by
  refine ⟨⟨hg.1.const_mul d, hg.2.1.const_mul d, ?_⟩, ?_⟩
  · exact (hg.2.2.const_mul (d ^ 2)).congr
      (Eventually.of_forall fun p => (phase_energy_scale s g d p).symm)
  · unfold phaseSobolevNorm
    simp only [phase_energy_scale, integral_const_mul, Real.sqrt_mul (sq_nonneg d),
      Real.sqrt_sq hd]

/-- An amplitude below any given positive threshold makes the hard-sphere
datum arbitrarily small in the full phase H⁹ norm. -/
theorem hard_small_datum {k : Kernel} (hk : k.γ = 1)
    (hunit : IntegrablePhaseSobolev (sobolevIndex k) (fun p => datum k 1 p.1 p.2))
    {d₀ ε : ℝ} (h₀ : 0 < d₀) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ d₀ ∧ IntegrablePhaseSobolev 9 (fun p => datum k d p.1 p.2) ∧
      phaseSobolevNorm 9 (fun p => datum k d p.1 p.2) < ε := by
  have hs : sobolevIndex k = 9 := by norm_num [sobolevIndex, widthExponent, hk]
  rw [hs] at hunit
  let g := fun p : Vel × Vel => datum k 1 p.1 p.2
  have hN : 0 ≤ phaseSobolevNorm 9 g := Real.sqrt_nonneg _
  let d := min d₀ (ε / (phaseSobolevNorm 9 g + 1))
  have hd : 0 < d := lt_min h₀ (by positivity)
  have he : (fun p : Vel × Vel => datum k d p.1 p.2) = fun p => d * g p := by
    funext p
    simp only [datum, g, one_mul, mul_assoc]
  obtain ⟨hi, hscale⟩ := phase_sobolev_scale hunit hd.le
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  rw [he]
  refine ⟨hi, ?_⟩
  rw [hscale]
  have hbd : d * (phaseSobolevNorm 9 g + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  change d * phaseSobolevNorm 9 g < ε
  linarith only [hbd, hd]

/-- The specific L²_v H⁶_x conclusion of Remark 2 at γ = 1. -/
theorem hard_mixed_blowup {k : Kernel} (hk : k.γ = 1) {f : Gas}
    (hf : SpatialSobolevBreakdown k f) : MixedBlowup f 6 (fun _ => 1) :=
  hf.2.1 6 (by norm_num [spatialIndex, widthExponent, hk])
    (by norm_num [sobolevIndex, widthExponent, hk])

end BoltzmannBlowup
