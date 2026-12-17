module

public import BoltzmannSoft.Sobolev.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real parts in the complex mixed Sobolev norm

Section 2.6. For Theorem 1 (`eq:sob`, (1.4)), we also allow complex
cutoffs. The norm still uses the Fourier transform in position alone.
`complex_spatial_energy_integrable` gives finiteness for compact smooth
functions. The additional step `mixed_norm_re_le` uses reflection of the
spatial frequency to show that taking the real part decreases the norm.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped ContDiff FourierTransform RealInnerProductSpace ComplexConjugate

namespace BoltzmannSoft

/-- Density in (ξ,v) of the squared mixed norm of a complex phase function. -/
def complexSpatialEnergy (s : ℝ) (g : Vel × Vel → ℂ) (p : Vel × Vel) : ℝ :=
  (1 + ‖p.1‖ ^ 2) ^ s * ‖spatialTransform g p‖ ^ 2

/-- The complex L²_v H^s_x norm on functions with integrable spatial energy. -/
def complexMixedNorm (s : ℝ) (g : Vel × Vel → ℂ) : ℝ :=
  Real.sqrt (∫ p, complexSpatialEnergy s g p ∂volume.prod volume)

/-- At every nonnegative order, smooth compactly supported complex functions
have finite spatial energy. This uses the full phase Schwartz estimate and
Plancherel in velocity. -/
theorem complex_spatial_energy_integrable {g : Vel × Vel → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (complexSpatialEnergy s g) (volume.prod volume) := by
  have hi : Integrable g (volume.prod volume) := hg.continuous.integrable_of_hasCompactSupport hc
  have hm := hg.continuous.measurable
  have hfull : Integrable (fun z => phaseWeight s z * ‖phaseFourier g z‖ ^ 2)
      (volume.prod volume) := by
    refine (phase_energy_iff hm hi s).mpr ?_
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ Vel Vel
    have hgc : HasCompactSupport (g ∘ e) := hc.comp_homeomorph e.toHomeomorph
    exact schwartz_phase_sobolev s (hgc.toSchwartzMap (hg.comp e.contDiff))
  refine phase_to_spatial hm hi (hg.continuous.memLp_of_hasCompactSupport hc) s ?_
  have hw : Measurable (fun z : Vel × Vel => (1 + ‖z.1‖ ^ 2) ^ s *
      ‖phaseFourier g z‖ ^ 2) := by
    have hphase := phase_fourier_measurable hm
    fun_prop
  refine hfull.mono' hw.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) hs) (sq_nonneg _)

/-- Conjugation reflects spatial frequency. Averaging with the reflected
conjugate therefore gives the Fourier transform of the real part. -/
theorem fourier_real_part {u : Vel → ℂ} (hu : Integrable u) (ξ : Vel) :
    2 * 𝓕 (fun x => ((u x).re : ℂ)) ξ = 𝓕 u ξ + conj (𝓕 u (-ξ)) := by
  have hi (η : Vel) : Integrable (fun x => fourierChar (-⟪x, η⟫) • u x) :=
    (Real.fourierIntegral_convergent_iff η).mpr hu
  have hc : Integrable (fun x => conj (fourierChar (-⟪x, -ξ⟫) • u x)) :=
    Complex.conjLIE.integrable_comp_iff.mpr (hi (-ξ))
  simp only [Real.fourier_eq]
  rw [← integral_const_mul, ← integral_conj, ← integral_add (hi ξ) hc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, map_mul,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [← mul_add, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem energy_real_part_le (s : ℝ) {g : Vel × Vel → ℂ}
    (hi : Integrable g (volume.prod volume)) :
    ∀ᵐ p : Vel × Vel ∂volume.prod volume,
      2 * spatialEnergy s (fun z => (g z).re) p ≤
        complexSpatialEnergy s g p + complexSpatialEnergy s g (-p.1,p.2) := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Vel))).ae
    hi.prod_left_ae] with p hp
  let u := fun x => g (x,p.2)
  have h : ‖2 * 𝓕 (fun x => ((u x).re : ℂ)) p.1‖ ≤
      ‖𝓕 u p.1‖ + ‖conj (𝓕 u (-p.1))‖ := by
    rw [fourier_real_part (u := u) hp]
    exact norm_add_le _ _
  rw [norm_mul, Complex.norm_two, Complex.norm_conj] at h
  simp only [spatialEnergy, complexSpatialEnergy, spatialTransform, norm_neg]
  rw [mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 2 * ‖𝓕 (fun x => ((u x).re : ℂ)) p.1‖ ^ 2 ≤ ‖𝓕 u p.1‖ ^ 2 + ‖𝓕 u (-p.1)‖ ^ 2
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (‖𝓕 u p.1‖ - ‖𝓕 u (-p.1)‖)]

/-- For a complex phase function of finite spatial energy, the real part has
no larger mixed norm. The reflection ξ ↦ −ξ preserves the Lebesgue measure
and leaves the Sobolev weight unchanged. -/
theorem mixed_norm_re_le {g : Vel × Vel → ℂ} {s : ℝ} (hi : Integrable g (volume.prod volume))
    (he : Integrable (complexSpatialEnergy s g) (volume.prod volume))
    (hr : Integrable (spatialEnergy s (fun z => (g z).re)) (volume.prod volume)) :
    mixedNorm s (fun p => (g p).re) ≤ complexMixedNorm s g := by
  let e := (MeasurableEquiv.neg Vel).prodCongr (MeasurableEquiv.refl Vel)
  have hp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have href := hp.integrable_comp_of_integrable he
  have h := integral_mono_ae (hr.const_mul 2) (he.add href) (energy_real_part_le s hi)
  rw [integral_const_mul, integral_add' he href] at h
  simp only [Function.comp_apply] at h
  rw [hp.integral_comp e.measurableEmbedding] at h
  apply Real.sqrt_le_sqrt
  linarith only [h]

end BoltzmannSoft
