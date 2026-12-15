module

public import BoltzmannBlowup.Fluid.Lift.AverageMoments
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The time Fourier factor on a transport line

The proof of `eq:lift` in §3, `sec:inverse`, uses a scalar frequency
identity. Mathlib uses the character with phase 2π, so the frequency
restriction is exactly k·z. The lemma `wave_average` computes the radial
average at one spatial frequency for any sufficiently large shell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise complexification of a real Schwartz function. -/
def complexify (f : 𝓢(E,ℝ)) : 𝓢(E,ℂ) := postcompCLM Complex.ofRealCLM f

/-- Pointwise real part of a complex Schwartz function. -/
def realPart (f : 𝓢(E,ℂ)) : 𝓢(E,ℝ) := postcompCLM Complex.reCLM f

/-- Evaluation of the complexified function. -/
@[simp] theorem complexify_apply (f : 𝓢(E,ℝ)) (x : E) : complexify f x = f x := rfl

/-- Evaluation of the real part. -/
@[simp] theorem realPart_apply (f : 𝓢(E,ℂ)) (x : E) : realPart f x = (f x).re := rfl

/-- The positive-frequency character in Mathlib's convention. -/
def wave (a : ℝ) : ℂ := Real.fourierChar a

/-- The phase is continuous. -/
@[fun_prop] theorem wave_continuous : Continuous wave := by
  unfold wave
  exact Real.continuous_fourierChar.subtype_val

/-- Absolute value one. -/
@[simp] theorem wave_norm (a : ℝ) : ‖wave a‖ = 1 := Circle.norm_coe _

/-- Character law for the phase. -/
theorem wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  rw [wave, AddChar.map_add_eq_mul, Circle.coe_mul]; rfl

/-- Time-frequency support of the prescribed temporal factor. -/
def TimeBand (φ : 𝓢(ℝ,ℝ)) (R : ℝ) : Prop :=
  ∀ ξ, 𝓕 (complexify φ) ξ ≠ 0 → |ξ| ≤ R

/-- Product of the temporal character and Fourier transform. -/
def temporal (φ : 𝓢(ℝ,ℝ)) (s ξ : ℝ) : ℂ :=
  wave (s*ξ) * 𝓕 (complexify φ) ξ

/-- Positive time translation followed by the time Fourier integral. -/
theorem temporal_transform (φ : 𝓢(ℝ,ℝ)) (s ξ : ℝ) :
    (∫ t : ℝ, φ t • wave ((s-t)*ξ)) = temporal φ s ξ := by
  rw [temporal, fourier_coe, Real.fourier_real_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [sub_mul, sub_eq_add_neg, wave_add, Circle.smul_def, smul_eq_mul, complexify_apply,
    Complex.real_smul]
  change _ = wave (s * ξ) * (wave (-(t * ξ)) * (φ t : ℂ))
  ring

/-- Time Fourier inversion on the Schwartz space. -/
theorem temporal_inverse (φ : 𝓢(ℝ,ℝ)) (s : ℝ) :
    (∫ ξ, temporal φ s ξ) = φ s := by
  calc
    _ = 𝓕⁻ (𝓕 (complexify φ)) s := by
      rw [fourierInv_coe, Real.fourierInv_eq]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [Real.inner_apply, mul_comm ξ, Circle.smul_def, smul_eq_mul]
      rfl
    _ = _ := by rw [FourierTransform.fourierInv_fourier_eq, complexify_apply]

/-- Scalar density weight in the time and velocity variables. -/
def pairWeight (φ : 𝓢(ℝ,ℝ)) (K : ℝ) (p : ℝ × Vel) : ℝ :=
  φ p.1 * cutoff (K⁻¹ • p.2)

/-- Transported spatial argument at which the amplitude is tested. -/
def pairPoint (s : ℝ) (y : Vel) (p : ℝ × Vel) : Vel :=
  y + (s - p.1) • p.2

/-- Integrability of the product weight. -/
theorem pairWeight_integrable (φ : 𝓢(ℝ,ℝ)) {K : ℝ} (hK : 0 < K) :
    Integrable (pairWeight φ K) (volume.prod volume) :=
  φ.integrable.mul_prod ((cutoff_smooth.continuous.comp
    (show Continuous (fun z : Vel => K⁻¹ • z) by fun_prop)).integrable_of_hasCompactSupport
      (cutoff_compact_scaled hK))

/-- Continuity of the product weight. -/
@[fun_prop] theorem pairWeight_continuous (φ : 𝓢(ℝ,ℝ)) (K : ℝ) :
    Continuous (pairWeight φ K) := by
  have h := cutoff_smooth.continuous
  unfold pairWeight
  fun_prop

/-- Continuity of the transported argument. -/
@[fun_prop] theorem pairPoint_continuous (s : ℝ) (y : Vel) :
    Continuous (pairPoint s y) := by unfold pairPoint; fun_prop

private theorem wave_reduce (φ : 𝓢(ℝ,ℝ)) (K s : ℝ) (y z k : Vel) :
    (∫ t : ℝ, pairWeight φ K (t,z) • wave ⟪k,pairPoint s y (t,z)⟫) =
      wave ⟪k,y⟫ * (cutoff (K⁻¹ • z) • temporal φ s ⟪k,z⟫) := by
  rw [← temporal_transform, ← integral_smul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [pairPoint, pairWeight, inner_add_right, real_inner_smul_right, wave_add,
    Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Exact evaluation of the radial and temporal oscillatory integral at one frequency. -/
theorem wave_average {φ : 𝓢(ℝ,ℝ)} {K R : ℝ} (hK : 0 < K) (hφ : TimeBand φ R)
    (s : ℝ) (y : Vel) {k : Vel} (hk : 0 < ‖k‖) (hR : R ≤ K * ‖k‖) :
    (∫ p : ℝ × Vel, pairWeight φ K p • wave ⟪k,pairPoint s y p⟫ ∂volume.prod volume) =
      wave ⟪k,y⟫ * ((K^2 / ‖k‖) • (φ s : ℂ)) := by
  have hi : Integrable (fun p => pairWeight φ K p • wave ⟪k,pairPoint s y p⟫)
      (volume.prod volume) := by
    apply (pairWeight_integrable φ hK).norm.mono' (by fun_prop)
    exact ae_of_all _ fun p => by rw [norm_smul, wave_norm, mul_one]
  have hc : Continuous (temporal φ s) := by unfold temporal; fun_prop
  have hs (ξ : ℝ) (hξ : temporal φ s ξ ≠ 0) : |ξ| ≤ K * ‖k‖ :=
    (hφ ξ (fun h => hξ (by simp [temporal, h]))).trans hR
  rw [integral_prod_symm _ hi]
  simp_rw [wave_reduce, integral_const_mul, shell_projection hK hk hc hs, temporal_inverse]

end BoltzmannBlowup.Fluid.Lift
