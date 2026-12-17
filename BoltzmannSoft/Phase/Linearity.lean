module

public import BoltzmannSoft.Phase.Euclidean
public import BoltzmannSoft.Phase.TimeGap

/-!
# Fourier linearity on the integrable phase Sobolev class

Theorem 1, `theo:main` (§2.4). The estimate of the phase Sobolev
distance uses `realPhaseFourier_sub` to replace the difference of
Fourier integrals by the Fourier integral of the difference.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft

variable {g b : Vel × Vel → ℝ}

/-- Fourier transform of a real phase density after complexification. -/
def realPhaseFourier (g : Vel × Vel → ℝ) : Vel × Vel → ℂ :=
  phaseFourier (fun z => (g z : ℂ))

/-- The Fourier transform of a difference of integrable real densities. -/
theorem realPhaseFourier_sub (hg : Measurable g) (hb : Measurable b)
    (hi : Integrable g (volume.prod volume)) (hj : Integrable b (volume.prod volume))
    (p : Vel × Vel) :
    realPhaseFourier (g - b) p = realPhaseFourier g p - realPhaseFourier b p := by
  have hm (f : Vel × Vel → ℝ) (hf : Measurable f) :
      Measurable (fun z => (f z : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hF (f : Vel × Vel → ℝ) (hf : Integrable f (volume.prod volume)) :
      Integrable (fun z : EuclideanPhase => (f z.ofLp : ℂ)) :=
    (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable hf.ofReal
  unfold realPhaseFourier
  rw [phaseFourier_eq_fourier (hm _ (hg.sub hb)) (hi.sub hj).ofReal,
    phaseFourier_eq_fourier (hm _ hg) hi.ofReal,
    phaseFourier_eq_fourier (hm _ hb) hj.ofReal,
    Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  simp only [Pi.sub_apply, Complex.ofReal_sub, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff _).mpr (hF _ hi))
    ((Real.fourierIntegral_convergent_iff _).mpr (hF _ hj))

end BoltzmannSoft
