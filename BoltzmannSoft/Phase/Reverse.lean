module

public import BoltzmannSoft.Phase.Summation
public import BoltzmannSoft.Phase.Adjacent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The reverse inequality for the dyadic difference formula

For bounded overlap at fractional order in Theorem 1
(`theo:main`, §2.4), we use five forward differences instead of
a first difference of the highest integer derivative. Together
`dyadic_sobolev` and `reverse_dyadic` give the two estimates needed
for the norm comparison at every order between 1/2 and 9/2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter BoltzmannSoft.Helmholtz
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft.PhaseDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The displacement in a unit direction is at most the reciprocal frequency. -/
theorem displacement_le {e : E} (he : ‖e‖ ≤ 1) (n : ℕ) :
    ‖step n • e‖ ≤ 1 / (2 : ℝ)^n := by
  have hs : 0 ≤ step n := by unfold step; positivity
  rw [norm_smul, Real.norm_of_nonneg hs]
  refine (mul_le_of_le_one_right hs he).trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The tenth power of the Fourier character difference is controlled by
the same crossover cost as in the adjoint-difference argument. -/
theorem symbol_upper {e : E} (he : ‖e‖ ≤ 1) (n : ℕ) (ξ : E) :
    ‖(fourierChar ⟪step n • e, ξ⟫ : ℂ) - 1‖ ^ 10 ≤
    (2 * π) ^ 10 * cost (Real.sqrt (1 + ‖ξ‖ ^ 2)) n := by
  have hp : 0 ≤ (2 * π) ^ 10 := by positivity
  rw [cost, mul_min_of_nonneg _ _ hp, mul_one, ← mul_pow]
  refine le_min (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  · refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, norm_one]
    linarith only [Real.pi_gt_three]
  · rw [fourierChar_apply, mul_comm _ Complex.I]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * ⟪step n • e, ξ⟫)).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
    have hx : ‖ξ‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    exact (mul_le_mul (displacement_le he n) hx (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, one_mul])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s : ℝ} {F : E → ℂ}

/-- Frequency-side bound for all finite sums of the difference energies. -/
theorem symbol_sum (hl : 1 ≤ 2*s) (hu : 2*s ≤ 9) (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) {e : E} (he : ‖e‖ ≤ 1) (N : ℕ) (ξ : E) :
    (∑ n ∈ Finset.range N, scale s n * ‖𝓕 (increment F (step n • e) 5) ξ‖ ^ 2) ≤
    (4 * (2 * π)^10) * energy s F ξ := by
  let D := Real.sqrt (1 + ‖ξ‖ ^ 2)
  have hD : 1 ≤ D := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hn (n : ℕ) :
      scale s n * ‖𝓕 (increment F (step n • e) 5) ξ‖ ^ 2 ≤
      ((2 * π)^10 * ‖𝓕 F ξ‖ ^ 2) * (scale s n * cost D n) := by
    rw [increment_fourier hi h₂, norm_mul, norm_pow, mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (symbol_upper he n ξ) (sq_nonneg _)) (scale_pos s n).le).trans_eq (by unfold D; ring)
  refine (Finset.sum_le_sum (fun n _ => hn n)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (scale_sum hD hl hu N) (by positivity)).trans_eq ?_
  have heq : D ^ (2*s) = (1 + ‖ξ‖ ^ 2) ^ s := by
    rw [Real.rpow_mul (by positivity : 0 ≤ D), Real.rpow_ofNat, Real.sq_sqrt (by positivity)]
  rw [heq, energy]
  ring

/-- Reverse estimate for fifth differences, uniform over finite scale
ranges and directions of norm at most one. -/
theorem reverse_dyadic (hl : 1 ≤ 2*s) (hu : 2*s ≤ 9) (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (hE : Integrable (energy s F))
    {e : E} (he : ‖e‖ ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, scale s n * ∫ z, ‖increment F (step n • e) 5 z‖ ^ 2) ≤
    (4 * (2 * π)^10) * ∫ ξ, energy s F ξ := by
  let g := fun n ξ => scale s n * ‖𝓕 (increment F (step n • e) 5) ξ‖ ^ 2
  have h (n : ℕ) : Integrable (g n) ∧
      (∫ ξ, g n ξ) = scale s n * ∫ z, ‖increment F (step n • e) 5 z‖ ^ 2 := by
    obtain ⟨ha,hb⟩ := increment_integrable hi h₂ (step n • e) 5
    obtain ⟨hc,hd⟩ := slice_plancherel ha hb
    exact ⟨hc.const_mul _,by rw [← hd, ← integral_const_mul]⟩
  have heq (n : ℕ) := (h n).2
  simp_rw [← heq]
  rw [← integral_finsetSum _ (fun n _ => (h n).1), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun n _ => (h n).1)) (hE.const_mul _)
    (symbol_sum hl hu hi h₂ he N)

/-- At nonnegative orders the inhomogeneous norm controls the L² term. -/
theorem square_le_energy (hs : 0 ≤ s) (hi : Integrable F)
    (h₂ : Integrable (fun x => ‖F x‖ ^ 2)) (hE : Integrable (energy s F)) :
    (∫ z, ‖F z‖ ^ 2) ≤ ∫ ξ, energy s F ξ := by
  obtain ⟨h₁,hp⟩ := slice_plancherel hi h₂
  rw [← hp]
  exact integral_mono h₁ hE fun ξ => le_mul_of_one_le_left (sq_nonneg _)
    (Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) hs)

end BoltzmannSoft.PhaseDifference
