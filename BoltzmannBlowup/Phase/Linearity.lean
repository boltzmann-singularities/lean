module

public import BoltzmannBlowup.Phase.Euclidean
public import BoltzmannBlowup.Phase.TimeGap

/-!
# Fourier linearity on the integrable phase Sobolev class

For the continuity clause of Theorem 1, `theo:main` (§2.5), we split
the solution in moving coordinates into the datum and the integrated
collision term. Linearity here is a statement about ordinary integrals,
with integrability of each density established separately.

Main declarations `realPhaseFourier_add`, `IntegrablePhaseSobolev.add` and
`PhaseContinuousOn.add_const`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannBlowup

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

/-- The Fourier transform of an integrable sum. -/
theorem realPhaseFourier_add (hg : Measurable g) (hb : Measurable b)
    (hi : Integrable g (volume.prod volume)) (hj : Integrable b (volume.prod volume))
    (p : Vel × Vel) :
    realPhaseFourier (g + b) p = realPhaseFourier g p + realPhaseFourier b p := by
  have h := realPhaseFourier_sub (hg.add hb) hb (hi.add hj) hj p
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- The sum of two integrable Sobolev functions has the same regularity. -/
theorem IntegrablePhaseSobolev.add {s : ℝ}
    (hi : IntegrablePhaseSobolev s g) (hj : IntegrablePhaseSobolev s b)
    (hg : Measurable g) (hb : Measurable b) :
    IntegrablePhaseSobolev s (g + b) := by
  refine ⟨hi.1.add hj.1, hi.2.1.add hj.2.1, ?_⟩
  have hm : Measurable (realPhaseFourier (g + b)) :=
    phase_fourier_measurable (Complex.continuous_ofReal.measurable.comp (hg.add hb))
  have hw : Measurable (fun p => phaseWeight s p * ‖realPhaseFourier (g + b) p‖ ^ 2) := by
    unfold phaseWeight
    fun_prop
  refine ((hi.2.2.add hj.2.2).const_mul (2 : ℝ)).mono' hw.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  change ‖phaseWeight s p * ‖realPhaseFourier (g + b) p‖ ^ 2‖ ≤
    2 * (phaseWeight s p * ‖realPhaseFourier g p‖ ^ 2 +
      phaseWeight s p * ‖realPhaseFourier b p‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)),
    realPhaseFourier_add hg hb hi.1 hj.1, ← mul_add, mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (phaseWeight_nonneg _ _)
  simpa using phase_norm_sub_sq (realPhaseFourier g p) (-realPhaseFourier b p)


/-- Adding fixed initial data preserves continuity in the phase norm. -/
theorem PhaseContinuousOn.add_const {s : ℝ} {S : Set ℝ} {F : ℝ → Vel × Vel → ℝ}
    (hc : PhaseContinuousOn s F S) (hj : IntegrablePhaseSobolev s b)
    (hm : ∀ u ∈ S, Measurable (F u)) (hb : Measurable b) :
    PhaseContinuousOn s (fun u => F u + b) S := by
  refine ⟨fun u hu => (hc.1 u hu).add hj (hm u hu) hb, ?_⟩
  intro t ht
  apply (hc.2 t ht).congr'
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  apply integral_congr_ae
  filter_upwards with p
  change phaseWeight s p * ‖realPhaseFourier (F u) p - realPhaseFourier (F t) p‖ ^ 2 =
    phaseWeight s p * ‖realPhaseFourier (F u + b) p - realPhaseFourier (F t + b) p‖ ^ 2
  rw [realPhaseFourier_add (hm u hu) hb (hc.1 u hu).1 hj.1,
      realPhaseFourier_add (hm t ht) hb (hc.1 t ht).1 hj.1,
      add_sub_add_right_eq_sub]

end BoltzmannBlowup
