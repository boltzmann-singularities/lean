module

public import BoltzmannBlowup.Phase.Plancherel
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier multipliers of repeated forward differences

For the pre-focus Sobolev conclusion of Theorem 1 (`theo:main`,
§2.5), directional differences give a convenient alternative to
integrating phase derivatives by parts. Translation, Plancherel and
the derivative at zero of the Fourier character identify the energies
needed for the limit.

Main declarations `symbol_limit`, `mode_eq` and `mode_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace Topology

namespace BoltzmannBlowup.PhaseDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Repeated forward difference in one fixed direction, before dividing
by any power of the step size. -/
def increment (F : E → ℂ) (a : E) : ℕ → E → ℂ
  | 0 => F
  | n+1 => fun x => increment F a n (x+a) - increment F a n x

/-- Translation and subtraction preserve the intersection of L¹ and L². -/
theorem increment_integrable {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (a : E) (j : ℕ) :
    Integrable (increment F a j) ∧ Integrable (fun x => ‖increment F a j x‖ ^ 2) := by
  induction j with
  | zero => exact ⟨hi,h₂⟩
  | succ j ih =>
    have hM := (memLp_two_iff_integrable_sq_norm ih.1.aestronglyMeasurable).mpr ih.2
    have hi' : Integrable (increment F a (j+1)) := (ih.1.comp_add_right a).sub ih.1
    exact ⟨hi', (memLp_two_iff_integrable_sq_norm hi'.aestronglyMeasurable).mp
      ((hM.comp_measurePreserving (measurePreserving_add_right volume a)).sub hM)⟩

private theorem fourier_sub_translate {F : E → ℂ} (hi : Integrable F) (a ξ : E) :
    𝓕 (fun x => F (x+a) - F x) ξ = ((fourierChar ⟪a, ξ⟫ : ℂ) - 1) * 𝓕 F ξ := by
  have ht : 𝓕 (fun x => F (x+a)) ξ = fourierChar ⟪a, ξ⟫ • 𝓕 F ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume
      (innerₗ E) F a) ξ
  rw [sub_mul, one_mul, ← smul_eq_mul (fourierChar ⟪a, ξ⟫ : ℂ), ← Circle.smul_def,
    ← ht, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  simp_rw [smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr (hi.comp_add_right a))
    ((Real.fourierIntegral_convergent_iff ξ).mpr hi)

/-- Fourier multiplier of a repeated increment with the `2π` convention. -/
theorem increment_fourier {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (a ξ : E) (j : ℕ) :
    𝓕 (increment F a j) ξ = ((fourierChar ⟪a, ξ⟫ : ℂ) - 1) ^ j * 𝓕 F ξ := by
  induction j with
  | zero => simp only [increment, pow_zero, one_mul]
  | succ j ih =>
    rw [increment, fourier_sub_translate (increment_integrable hi h₂ a j).1, ih,
      pow_succ', mul_assoc]

/-- Absolute value of the Fourier multiplier divided by its real step. -/
def symbol (h r : ℝ) : ℝ := ‖h⁻¹ • ((fourierChar (h * r) : ℂ) - 1)‖

/-- Derivative of the Fourier character gives the limiting normalisation. -/
theorem symbol_limit (r : ℝ) :
    Tendsto (fun h => symbol h r) (𝓝[>] 0) (𝓝 (‖r‖ * (2 * π))) := by
  have hd := (Real.hasDerivAt_fourierChar (0 * r)).scomp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const r)
  have hl := hd.tendsto_slope_zero_right.norm
  simp only [Function.comp_apply, zero_mul, zero_add, one_mul,
    AddChar.map_zero_eq_one, Circle.coe_one, mul_one] at hl
  rw [norm_smul r, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hl
  exact hl

/-- The squared transform of an increment with normalised step. -/
def mode (F : E → ℂ) (j : ℕ) (e : E) (h : ℝ) (ξ : E) : ℝ :=
  symbol h ⟪e, ξ⟫ ^ (2*j) * ‖𝓕 F ξ‖ ^ 2

/-- Exact identity for the integrand in the difference quotient. -/
theorem mode_eq {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (j : ℕ) (e : E) (h : ℝ) (ξ : E) :
    mode F j e h ξ = ‖h⁻¹‖ ^ (2*j) * ‖𝓕 (increment F (h • e) j) ξ‖ ^ 2 := by
  rw [mode, symbol, norm_smul, increment_fourier hi h₂, real_inner_smul_left,
    norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm j 2, mul_assoc]

/-- Plancherel for the normalised quotient, including absolute integrability. -/
theorem mode_integral {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (j : ℕ) (e : E) (h : ℝ) :
    Integrable (mode F j e h) ∧
    (∫ ξ, mode F j e h ξ) = ‖h⁻¹‖ ^ (2*j) * ∫ x, ‖increment F (h • e) j x‖ ^ 2 := by
  obtain ⟨ha,hb⟩ := increment_integrable hi h₂ (h • e) j
  obtain ⟨hc,hd⟩ := slice_plancherel ha hb
  rw [funext (mode_eq hi h₂ j e h)]
  refine ⟨hc.const_mul _, ?_⟩
  rw [integral_const_mul, hd]

end BoltzmannBlowup.PhaseDifference
