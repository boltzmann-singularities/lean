module

public import BoltzmannBlowup.Sobolev.Hard
public import BoltzmannBlowup.Truncation.Average

/-!
# The uniform phase Sobolev multiplier in §2.9

In Remark 3 (`rem:schwartz`, (1.6), `eq:truncation`), the velocity
factor exp(−V²/R²) is a bounded multiplier at the critical order.
`IntegrablePhaseSobolev.velocity_gaussian` proves the estimate throughout
the integrable phase Sobolev class, with a single bound for 0 ≤ s ≤ 9.
The proof combines the Gaussian Fourier identity with the squared
estimate for an average of translations. The pointwise Fourier
representatives are unchanged by almost everywhere modifications.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real

namespace BoltzmannBlowup

/-- The two iterated Fourier integrals agree at every frequency if the
input functions agree almost everywhere on phase space. -/
theorem phaseFourier_congr_ae {f g : Vel × Vel → ℂ} (h : f =ᵐ[volume.prod volume] g) :
    phaseFourier f = phaseFourier g := by
  have hs : MeasurePreserving (@Prod.swap Vel Vel) (volume.prod volume)
      (volume.prod volume) := Measure.measurePreserving_swap
  have h' : ∀ᵐ v : Vel ∂volume, ∀ᵐ x : Vel ∂volume, f (x, v) = g (x, v) :=
    Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae h)
  funext p
  rw [phaseFourier, phaseFourier, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [h'] with v hv
  have he : spatialTransform f (p.1, v) = spatialTransform g (p.1, v) := by
    rw [spatialTransform, spatialTransform, Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    simp only [hx]
  rw [he]

/-- Sobolev membership and the phase norm are independent of the representative. -/
theorem IntegrablePhaseSobolev.congr_norm {f g : Vel × Vel → ℝ} {s : ℝ}
    (hf : IntegrablePhaseSobolev s f) (h : f =ᵐ[volume.prod volume] g) :
    IntegrablePhaseSobolev s g ∧ phaseSobolevNorm s g = phaseSobolevNorm s f := by
  have he : phaseFourier (fun z => (f z : ℂ)) = phaseFourier (fun z => (g z : ℂ)) :=
    phaseFourier_congr_ae (h.mono fun _ hz => congrArg Complex.ofReal hz)
  refine ⟨⟨hf.1.congr h, hf.2.1.ae_eq h, ?_⟩, ?_⟩
  · rw [← he]
    exact hf.2.2
  · rw [phaseSobolevNorm, phaseSobolevNorm, he]

private theorem velocity_gaussian_measurable {s R : ℝ} {f : Vel × Vel → ℝ}
    (hf : IntegrablePhaseSobolev s f) (hm : Measurable f)
    (hs : 0 ≤ s) (hs' : s ≤ 9) (hR : 2 ≤ R) :
    let g := fun z : Vel × Vel => Real.exp (-(bracket z.2 ^ 2) / R ^ 2) * f z
    IntegrablePhaseSobolev s g ∧
      phaseSobolevNorm s g ≤ Real.sqrt gaussianAverageCost * phaseSobolevNorm s f := by
  intro g
  have hmg : Measurable g := by unfold g bracket; fun_prop
  have hw (a : ℝ) (ha : a ≤ 0) : Real.exp (a / R ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
  have hle : ∀ᵐ p ∂volume.prod volume, ‖g p‖ ≤ ‖f p‖ := by
    refine Eventually.of_forall fun p => ?_
    rw [show g p = _ from rfl, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _ (neg_nonpos.mpr (sq_nonneg _)))
  obtain ⟨hi, hbound⟩ := gaussian_average_phase_bound hs hs' hR
    (phase_fourier_measurable hm.complex_ofReal) (phase_fourier_measurable hmg.complex_ofReal)
    hf.2.2 (fun p => by
      simp only [g, Complex.ofReal_mul]
      rw [phaseFourier_velocity_gaussian hm.complex_ofReal hf.1.ofReal,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw _ (by norm_num)))
  refine ⟨⟨hf.1.mono hmg.aestronglyMeasurable hle, hf.2.1.mono hmg.aestronglyMeasurable hle, hi⟩, ?_⟩
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_mul gaussianAverageCost_nonneg _)

/-- The velocity multiplier in §2.9 (`sec:schwartz`) is uniformly bounded for
all R ≥ 2 and all orders between zero and nine. -/
theorem IntegrablePhaseSobolev.velocity_gaussian {s R : ℝ} {f : Vel × Vel → ℝ}
    (hf : IntegrablePhaseSobolev s f) (hs : 0 ≤ s) (hs' : s ≤ 9) (hR : 2 ≤ R) :
    IntegrablePhaseSobolev s (fun z => Real.exp (-(bracket z.2 ^ 2) / R ^ 2) * f z) ∧
      phaseSobolevNorm s (fun z => Real.exp (-(bracket z.2 ^ 2) / R ^ 2) * f z) ≤
        Real.sqrt gaussianAverageCost * phaseSobolevNorm s f := by
  have hm := hf.1.aestronglyMeasurable
  obtain ⟨hi, he⟩ := hf.congr_norm hm.ae_eq_mk
  obtain ⟨hg, hb⟩ := velocity_gaussian_measurable hi hm.measurable_mk hs hs' hR
  have he' : (fun z => Real.exp (-(bracket z.2 ^ 2) / R ^ 2) * hm.mk f z) =ᵐ[volume.prod volume]
      (fun z => Real.exp (-(bracket z.2 ^ 2) / R ^ 2) * f z) := by
    filter_upwards [hm.ae_eq_mk] with z hz
    rw [hz]
  obtain ⟨hi', hh⟩ := hg.congr_norm he'
  exact ⟨hi', hh.le.trans (hb.trans_eq (congrArg (Real.sqrt gaussianAverageCost * ·) he))⟩

end BoltzmannBlowup
