module

public import BoltzmannSoft.Phase.Interpretation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Passing to the limit in phase Fourier estimates

For the uniform convergence argument in Theorem 1 (`theo:main`,
§2.4), `fourier_limit` applies dominated convergence to each
frequency. `energy_limit` then uses Fatou's lemma to preserve a
uniform squared Sobolev norm bound under this limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped FourierTransform ENNReal

namespace BoltzmannSoft.VelocityPartition

variable {F : Finset ℕ → Vel × Vel → ℝ} {G A : Vel × Vel → ℝ}

/-- A common integrable bound and pointwise convergence give pointwise
convergence of the phase Fourier integrals. -/
theorem fourier_limit
    (hm : ∀ J, Measurable (F J)) (hi : ∀ J, Integrable (F J) (volume.prod volume))
    (hG : Measurable G) (hGi : Integrable G (volume.prod volume))
    (hA : Integrable A (volume.prod volume)) (hb : ∀ J z, ‖F J z‖ ≤ A z)
    (hc : ∀ z, Tendsto (fun J => F J z) atTop (𝓝 (G z))) (p : Vel × Vel) :
    Tendsto (fun J => realPhaseFourier (F J) p) atTop (𝓝 (realPhaseFourier G p)) := by
  let f := fun J (x : EuclideanPhase) => (F J x.ofLp : ℂ)
  let g := fun x : EuclideanPhase => (G x.ofLp : ℂ)
  let ξ := WithLp.toLp 2 p
  have he (J : Finset ℕ) : realPhaseFourier (F J) p = 𝓕 (f J) ξ :=
    phaseFourier_eq_fourier (hm J).complex_ofReal (hi J).ofReal p
  have hg : realPhaseFourier G p = 𝓕 g ξ :=
    phaseFourier_eq_fourier hG.complex_ofReal hGi.ofReal p
  have hA' := (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable hA
  have hfi (J : Finset ℕ) : Integrable (f J) :=
    (WithLp.volume_preserving_ofLp Vel Vel).integrable_comp_of_integrable (hi J).ofReal
  simp_rw [he,hg,Real.fourier_eq]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun J =>
    ((Real.fourierIntegral_convergent_iff ξ).mpr (hfi J)).aestronglyMeasurable)
    (Eventually.of_forall fun J => ae_of_all _ fun x => ?_) hA'
    (ae_of_all _ fun x => ?_)
  · simp only [Circle.norm_smul,f,Complex.norm_real,Function.comp_apply]
    exact hb J x.ofLp
  · exact (tendsto_const_nhds.smul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hc x.ofLp)))

/-- Fatou's lemma for a common upper bound on the phase Sobolev
integrals of a family with pointwise convergent transforms. -/
theorem energy_limit {s M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ J, IntegrablePhaseSobolev s (F J))
    (hb : ∀ J, (∫ p, phaseWeight s p * ‖realPhaseFourier (F J) p‖ ^ 2
      ∂volume.prod volume) ≤ M)
    (hG : Integrable G (volume.prod volume))
    (hc : ∀ p, Tendsto (fun J => realPhaseFourier (F J) p) atTop (𝓝 (realPhaseFourier G p))) :
    Integrable (fun p => phaseWeight s p * ‖realPhaseFourier G p‖ ^ 2) (volume.prod volume) ∧
    (∫ p, phaseWeight s p * ‖realPhaseFourier G p‖ ^ 2 ∂volume.prod volume) ≤ M := by
  let H := fun f p => phaseWeight s p * ‖realPhaseFourier f p‖ ^ 2
  have hm : Measurable (H G) := by
    have h := realPhaseFourier_measurable hG
    unfold H phaseWeight
    fun_prop
  have hn (f : Vel × Vel → ℝ) : 0 ≤ᵐ[volume.prod volume] H f :=
    ae_of_all _ fun p => mul_nonneg (phaseWeight_nonneg _ _) (sq_nonneg _)
  have hh (J : Finset ℕ) : Integrable (H (F J)) (volume.prod volume) := (hi J).2.2
  have hfat := lintegral_liminf_le' (u := atTop) (μ := volume.prod volume)
    (f := fun J p => ENNReal.ofReal (H (F J) p))
    (fun J => (hh J).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hlim : (∫⁻ p, ENNReal.ofReal (H G p) ∂volume.prod volume) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ (hfat.trans ?_)
    · refine lintegral_mono fun p => le_of_eq ?_
      exact (ENNReal.tendsto_ofReal (((hc p).norm.pow 2).const_mul (phaseWeight s p))).liminf_eq.symm
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun J => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hh J) (hn _)]
    exact ENNReal.ofReal_le_ofReal (hb J)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (hn _)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hn G) hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal hM)

end BoltzmannSoft.VelocityPartition
