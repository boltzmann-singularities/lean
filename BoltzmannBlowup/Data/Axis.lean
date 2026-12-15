module

public import BoltzmannBlowup.Phase.Plancherel
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier control by directional derivatives, §2.1

For the initial regularity assertion of Theorem 1 (`theo:main`) we
use the velocity version of (2.1), `eq:chain`, at fixed y = x + v.
In `axis_energy_lower` a pure directional derivative controls powers of
the corresponding frequency coordinate. In `axis_energy_integral` we use
Plancherel to control the L² integral by a Fréchet derivative norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace BoltzmannBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared Fourier amplitude of the nth pure derivative in direction e. -/
def axisEnergy (f : E → ℝ) (n : ℕ) (e ξ : E) : ℝ :=
  ‖𝓕 (fun x => iteratedFDeriv ℝ n (Complex.ofRealLI ∘ f) x (fun _ => e)) ξ‖ ^ 2

private theorem complex_derivative_integrable {f : E → ℝ} {n : ℕ} (hc : ContDiff ℝ ∞ f)
    (hi : Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖)) :
    Integrable (iteratedFDeriv ℝ n (Complex.ofRealLI ∘ f)) := by
  have h : ContDiff ℝ ∞ (Complex.ofRealLI ∘ f) := Complex.ofRealCLM.contDiff.comp hc
  apply (integrable_norm_iff
    (h.continuous_iteratedFDeriv (m := n) (by simp)).aestronglyMeasurable).mp
  exact hi.congr (ae_of_all _ fun _ =>
    (Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc.contDiffAt (i := n) (by simp)).symm)

/-- Differentiation gains the nth power of the frequency coordinate in the transform. -/
theorem axis_energy_lower {f : E → ℝ} {n : ℕ} (hc : ContDiff ℝ ∞ f)
    (hi : ∀ j : ℕ, j ≤ n → Integrable (fun x => ‖iteratedFDeriv ℝ j f x‖)) (e ξ : E) :
    (‖⟪ξ, e⟫‖ ^ 2) ^ n * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 ≤ axisEnergy f n e ξ := by
  let F := Complex.ofRealLI ∘ f
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hc
  have hI (j : ℕ) (hj : (j : ℕ∞) ≤ n) : Integrable (iteratedFDeriv ℝ j F) :=
    complex_derivative_integrable hc (hi j (ENat.natCast_le_natCast.mp hj))
  have he := Real.fourier_continuousMultilinearMap_apply (v := ξ)
    (m := fun _ => e) (hI n le_rfl)
  rw [Real.fourier_iteratedFDeriv (hF.of_le (by simp)) hI le_rfl,
    VectorFourier.fourierPowSMulRight_apply] at he
  have hπ : 1 ≤ (2 * π) ^ n := one_le_pow₀ (by linarith [pi_gt_three])
  unfold axisEnergy
  rw [← he]
  simp only [neg_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow, norm_neg, norm_mul,
    Complex.norm_real, Complex.norm_I, norm_of_nonneg pi_pos.le, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [← pow_mul, Nat.mul_comm 2, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact le_mul_of_one_le_left (by positivity) hπ

/-- Plancherel for one unit direction, with an upper bound independent of the direction. -/
theorem axis_energy_integral {f : E → ℝ} {n : ℕ} (hc : ContDiff ℝ ∞ f)
    (hi : Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖))
    (h₂ : Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖ ^ 2))
    {e : E} (he : ‖e‖ = 1) :
    Integrable (axisEnergy f n e) ∧ (∫ ξ, axisEnergy f n e ξ) ≤
      ∫ x, ‖iteratedFDeriv ℝ n f x‖ ^ 2 := by
  let F := Complex.ofRealLI ∘ f
  let g := fun x => iteratedFDeriv ℝ n F x (fun _ => e)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hc
  have hg : Continuous g :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ (fun _ => e)).continuous.comp
      (hF.continuous_iteratedFDeriv (m := n) (by simp))
  have hbound (x : E) : ‖g x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
    refine ((iteratedFDeriv ℝ n F x).le_opNorm (fun _ => e)).trans ?_
    simp only [he, Finset.prod_const_one, mul_one]
    exact le_of_eq (Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc.contDiffAt (by simp))
  have hg₁ : Integrable g := hi.mono' hg.aestronglyMeasurable (ae_of_all _ hbound)
  have hsq (x : E) : ‖g x‖ ^ 2 ≤ ‖iteratedFDeriv ℝ n f x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hbound x) _
  have hg₂ : Integrable (fun x => ‖g x‖ ^ 2) := by
    refine h₂.mono' (hg.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (norm_of_nonneg (sq_nonneg _)).le.trans (hsq x)
  obtain ⟨hint, hval⟩ := slice_plancherel hg₁ hg₂
  exact ⟨hint, hval.le.trans (integral_mono hg₂ h₂ hsq)⟩

end BoltzmannBlowup
