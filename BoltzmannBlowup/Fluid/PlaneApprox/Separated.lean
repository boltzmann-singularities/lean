module

public import BoltzmannBlowup.Fluid.PlaneApprox.Spectrum

/-!
# Spectral admissibility of each separated target

In §3, `eq:lift` (3.1) and `eq:net` (3.3), `paper_separated`
converts the product formula to unnormalised frequencies.
The lemma `separated_admissible` also supplies absolute integrability
of the field and checks the divergence constraint at every time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter SchwartzMap
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.PlaneApprox

open Lift

/-- Return the product spectrum to the convention of (3.1). -/
theorem paper_separated (φ : TimeProfile) (u : Spectrum) (i : Fin 3) :
    JointLift.paperTransform (separated φ u).U i =
      JointLift.spectrum (separated φ u).U i ∘
        (fun p : JointLift.Space => (2*π)⁻¹ • p) := by
  rw [JointLift.spectrum_eq_paper]
  funext p
  simp only [Function.comp_apply, smul_inv_smul₀ (by positivity : 2*π ≠ 0)]

/-- The normalised joint spectrum is smooth in all four variables. -/
theorem separated_smooth (φ : TimeProfile) (u : Spectrum) (i : Fin 3) :
    ContDiff ℝ ∞ (JointLift.spectrum (separated φ u).U i) := by
  rw [separated_spectrum]
  exact (((𝓕 (complexify φ.value) : 𝓢(ℝ,ℂ)).smooth ⊤).comp contDiff_fst).mul
    (((spatialMode u i).smooth ⊤).comp contDiff_snd)

/-- Each time factor times a synthesised spatial field has the joint
spectral assumptions required by (3.1). -/
theorem separated_admissible (φ : TimeProfile) (u : Spectrum) :
    Admissible (separated φ u).U := by
  have hl : ContDiff ℝ ∞ (fun p : JointLift.Space => (2*π)⁻¹ • p) := by fun_prop
  constructor
  · exact (φ.value.continuous.comp continuous_fst).smul
      ((synthesis u.modes).continuous.comp continuous_snd)
  · rw [Measure.volume_eq_prod ℝ Vel]
    exact φ.value.integrable.smul_prod (synthesis u.modes).integrable
  · intro t x
    rw [separated_U]
    simp only [spatialDerivative_smul _ _ u.mem.differentiable,Pi.smul_apply,PiLp.smul_apply,
      smul_eq_mul,← Finset.mul_sum,u.solenoidal x,mul_zero]
  · intro i
    rw [paper_separated]
    exact (separated_smooth φ u i).comp hl
  · intro i
    rw [paper_separated]
    exact (separated_support φ u i).1.comp_smul (by positivity : (2*π)⁻¹ ≠ 0)
  · intro i p hp hz
    rw [paper_separated] at hp
    exact (separated_support φ u i).2 _ (tsupport_comp_subset_preimage _ hl.continuous hp)
      (by simp only [Prod.smul_snd,hz,smul_zero])

end BoltzmannBlowup.Fluid.PlaneApprox
