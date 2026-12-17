module

public import BoltzmannSoft.Phase.Euclidean
public import BoltzmannSoft.Sobolev.Norm
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Finiteness of all local mixed norms in Theorem 1 (`eq:sob`, (1.4))

Section 2.6. A smooth compactly supported phase function is Schwartz on Euclidean
six-space. Its Fourier transform remains Schwartz after multiplication by
any real power of the Japanese bracket. The result `compact_phase_sobolev`
and the velocity Plancherel lemma give the finite values before the focus.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter SchwartzMap
open scoped FourierTransform ContDiff

namespace BoltzmannSoft

/-- Squared weighted integrability of the Euclidean Fourier transform
of a Schwartz phase function. -/
theorem schwartz_phase_sobolev (s : ℝ) (g : 𝓢(EuclideanPhase, ℂ)) :
    Integrable (fun z : EuclideanPhase => (1 + ‖z‖ ^ 2) ^ s * ‖𝓕 g z‖ ^ 2) := by
  let G := smulLeftCLM ℂ (fun z : EuclideanPhase => (1 + ‖z‖ ^ 2) ^ (s / 2)) (𝓕 g)
  have hG := G.memLp 2 volume
  refine ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG).congr
    (Eventually.of_forall fun z => ?_)
  change ‖G z‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ s * ‖𝓕 g z‖ ^ 2
  unfold G
  rw [smulLeftCLM_apply_apply (Function.hasTemperateGrowth_one_add_norm_sq_rpow EuclideanPhase (s / 2)),
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)]
  norm_num

/-- Smooth compact supports in phase space have finite full Sobolev
energy at every real order. -/
theorem compact_phase_sobolev {g : Vel × Vel → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (s : ℝ) : IntegrablePhaseSobolev s g := by
  have hi : Integrable g (volume.prod volume) := hg.continuous.integrable_of_hasCompactSupport hc
  refine ⟨hi, hg.continuous.memLp_of_hasCompactSupport hc, ?_⟩
  refine (phase_energy_iff hg.continuous.measurable.complex_ofReal hi.ofReal s).mpr ?_
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Vel Vel
  have hgc : HasCompactSupport (Complex.ofRealCLM ∘ g ∘ e) :=
    (hc.comp_homeomorph e.toHomeomorph).comp_left rfl
  have hgs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g ∘ e) :=
    Complex.ofRealCLM.contDiff.comp (hg.comp e.contDiff)
  exact schwartz_phase_sobolev s (hgc.toSchwartzMap hgs)

/-- Smoothness before focusing implies finiteness of the localised
mixed norms without restricting their order from above. -/
theorem cutoff_mixed_finite {g χ : Vel × Vel → ℝ}
    (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p => χ p * g p) (volume.prod volume) ∧
      Integrable (spatialEnergy s (fun p => χ p * g p)) (volume.prod volume) := by
  have hgs := hχ.mul hg
  have hfull := compact_phase_sobolev hgs hc.mul_right s
  exact ⟨hfull.1, spatialEnergy_integrable hgs.continuous.measurable hfull hs le_rfl⟩

end BoltzmannSoft
