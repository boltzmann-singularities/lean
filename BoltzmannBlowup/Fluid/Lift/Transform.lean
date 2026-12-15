module

public import BoltzmannBlowup.Fluid.Lift.Frequency

/-!
# Recovery of a scalar spatial mode

Section §3, `sec:inverse`, `eq:lift`. The exact right inverse for one
separated scalar component is `scalar_exact`. The spatial Fourier
multiplier is the norm of the frequency. The normalisation of the radial
primitive compensates this multiplier by the reciprocal norm. Reality
is enforced by taking the real part after Fourier inversion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

variable {φ : 𝓢(ℝ,ℝ)} {K R : ℝ} {u g : 𝓢(Vel,ℂ)}

private theorem transform_swap (φ : 𝓢(ℝ,ℝ)) (hK : 0 < K) (g : 𝓢(Vel,ℂ))
    (s : ℝ) (y : Vel) :
    (∫ p : ℝ × Vel, pairWeight φ K p • (𝓕⁻ g) (pairPoint s y p) ∂volume.prod volume) =
      ∫ k : Vel, (∫ p : ℝ × Vel, pairWeight φ K p • wave ⟪k,pairPoint s y p⟫
        ∂volume.prod volume) * g k := by
  let F := fun (p : ℝ × Vel) k => (pairWeight φ K p • wave ⟪k,pairPoint s y p⟫) * g k
  have hi : Integrable (Function.uncurry F) ((volume.prod volume).prod volume) := by
    refine ((pairWeight_integrable φ hK).norm.mul_prod g.integrable.norm).mono'
      (by unfold F; fun_prop) (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, F, norm_mul, norm_smul, wave_norm, mul_one, le_rfl]
  have he := integral_integral_swap hi
  simp_rw [← integral_mul_const]
  refine Eq.trans ?_ he
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [fourierInv_coe, Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [F, wave, smul_mul_assoc]

private theorem wave_times_mode (hK : 0 < K) (hφ : TimeBand φ R)
    (hu : ∀ k, u k ≠ 0 → 0 < ‖k‖ ∧ R ≤ K * ‖k‖)
    (hg : ∀ k, g k = ‖k‖ • u k) (s : ℝ) (y k : Vel) :
    (∫ p : ℝ × Vel, pairWeight φ K p • wave ⟪k,pairPoint s y p⟫ ∂volume.prod volume) * g k =
      (K^2 * φ s) • (wave ⟪k,y⟫ * u k) := by
  by_cases hn : u k = 0
  · simp [hg, hn]
  obtain ⟨hk, hR⟩ := hu k hn
  rw [wave_average hK hφ s y hk hR, hg]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
  have hkn : (‖k‖ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Fourier recovery at the level of a complex-valued spatial component. -/
theorem scalar_complex (hK : 0 < K) (hφ : TimeBand φ R)
    (hu : ∀ k, u k ≠ 0 → 0 < ‖k‖ ∧ R ≤ K * ‖k‖)
    (hg : ∀ k, g k = ‖k‖ • u k) (s : ℝ) (y : Vel) :
    (∫ p : ℝ × Vel, pairWeight φ K p • (𝓕⁻ g) (pairPoint s y p) ∂volume.prod volume) =
      (K^2 * φ s) • (𝓕⁻ u) y := by
  rw [transform_swap φ hK g s y]
  simp_rw [wave_times_mode hK hφ hu hg s y]
  rw [integral_smul, fourierInv_coe, Real.fourierInv_eq]
  simp only [Circle.smul_def, smul_eq_mul, wave]

private theorem pair_real (φ : 𝓢(ℝ,ℝ)) (hK : 0 < K) (g : 𝓢(Vel,ℂ))
    (s : ℝ) (y : Vel) :
    (∫ t : ℝ, φ t * ∫ z : Vel, cutoff (K⁻¹ • z) * realPart g (y + (s - t) • z)) =
      (∫ p : ℝ × Vel, pairWeight φ K p • g (pairPoint s y p) ∂volume.prod volume).re := by
  have hi : Integrable (fun p : ℝ × Vel => pairWeight φ K p • g (pairPoint s y p))
      (volume.prod volume) := by
    obtain ⟨C, _, he⟩ := g.decay 0 0
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at he
    refine ((pairWeight_integrable φ hK).norm.mul_const C).mono'
      (by fun_prop) (ae_of_all _ fun p => ?_)
    simp only [norm_smul]
    exact mul_le_mul_of_nonneg_left (he _) (norm_nonneg _)
  let F := fun p : ℝ × Vel => pairWeight φ K p • g (pairPoint s y p)
  change _ = Complex.reCLM (∫ p, F p ∂volume.prod volume)
  rw [← Complex.reCLM.integral_comp_comm hi, integral_prod _ (Complex.reCLM.integrable_comp hi)]
  simp only [pairWeight, pairPoint, map_smul, smul_eq_mul, Complex.reCLM_apply,
    realPart_apply, mul_assoc, integral_const_mul]

/-- The scalar recovery formula for the signed amplitude. -/
theorem scalar_exact (hK : 0 < K) (hφ : TimeBand φ R)
    (hu : ∀ k, u k ≠ 0 → 0 < ‖k‖ ∧ R ≤ K * ‖k‖)
    (hg : ∀ k, g k = ‖k‖ • u k) (s : ℝ) (y : Vel) :
    (K⁻¹)^2 * (∫ t : ℝ, φ t * ∫ z : Vel,
      cutoff (K⁻¹ • z) * realPart (𝓕⁻ g) (y + (s - t) • z)) =
      φ s * realPart (𝓕⁻ u) y := by
  rw [pair_real φ hK _ s y, scalar_complex hK hφ hu hg,
    Complex.real_smul, Complex.re_ofReal_mul, realPart_apply]
  field_simp

end BoltzmannBlowup.Fluid.Lift
