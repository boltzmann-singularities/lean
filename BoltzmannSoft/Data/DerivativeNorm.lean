module

public import BoltzmannSoft.Data.Axis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Controlling a Sobolev norm by a finite number of derivatives

For the initial phase H^s assertion of Theorem 1 (`theo:main`, §1.2)
we use a direct Fourier estimate in velocity at almost every fixed
y = x + v. At large frequencies a single coordinate controls the full
weight. Thus `derivative_sobolev_bound` applies Plancherel separately
to the pure derivatives in an orthonormal basis, with constants
independent of y.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace BoltzmannSoft

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem large_coordinate {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    {ξ : E} (h : ¬ ‖ξ‖ ^ 2 ≤ m) :
    ∃ i, 1 + ‖ξ‖ ^ 2 ≤ (1 + (m : ℝ)) * ‖⟪ξ, b i⟫‖ ^ 2 := by
  by_contra! hn
  have hsum : ∑ i, (1 + (m : ℝ)) * ‖⟪ξ, b i⟫‖ ^ 2 ≤
      ∑ _ : Fin m, (1 + ‖ξ‖ ^ 2) := Finset.sum_le_sum fun i _ => (hn i).le
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_left, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact h (by linarith)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem sobolev_pointwise {f : E → ℝ} {n m : ℕ} {s : ℝ}
    (hsn : s ≤ n) (hc : ContDiff ℝ ∞ f)
    (hi : ∀ j : ℕ, j ≤ n → Integrable (fun x => ‖iteratedFDeriv ℝ j f x‖))
    (b : OrthonormalBasis (Fin m) ℝ E) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 ≤
      (1 + (m : ℝ)) ^ n * (‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 +
        ∑ i, axisEnergy f n (b i) ξ) := by
  let F := fun x => (f x : ℂ)
  have hweight := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1 + ‖ξ‖ ^ 2 from le_add_of_nonneg_right (sq_nonneg _)) hsn
  rw [Real.rpow_natCast] at hweight
  have hnn (i : Fin m) : 0 ≤ axisEnergy f n (b i) ξ := sq_nonneg _
  by_cases h : ‖ξ‖ ^ 2 ≤ m
  · apply mul_le_mul (hweight.trans (pow_le_pow_left₀ (by positivity)
      (add_le_add_right h 1) n)) _ (sq_nonneg _) (by positivity)
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn i)
  obtain ⟨i, hξ⟩ := large_coordinate b h
  have hs := Finset.single_le_sum (s := Finset.univ) (fun j _ => hnn j)
    (Finset.mem_univ i)
  calc
    _ ≤ ((1 + (m : ℝ)) * ‖⟪ξ, b i⟫‖ ^ 2) ^ n * ‖𝓕 F ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hweight.trans (pow_le_pow_left₀ (by positivity) hξ n))
        (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (((axis_energy_lower hc hi (b i) ξ).trans hs).trans
          (le_add_of_nonneg_left (sq_nonneg _))) (by positivity)

/-- An inhomogeneous Fourier Hˢ bound on finite-dimensional real inner product spaces.
The L¹ assumptions justify differentiating under Fourier transformation.
Only the zeroth and nth derivatives enter the L² estimate. -/
theorem derivative_sobolev_bound {f : E → ℝ} {n : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hsn : s ≤ n) (hc : ContDiff ℝ ∞ f)
    (hi : ∀ j : ℕ, j ≤ n → Integrable (fun x => ‖iteratedFDeriv ℝ j f x‖))
    (h₂ : Integrable (fun x => ‖f x‖ ^ 2))
    (hn : Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖ ^ 2)) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2) ∧
      (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2) ≤
        (1 + (Module.finrank ℝ E : ℝ)) ^ n *
          ((∫ x, ‖f x‖ ^ 2) + (Module.finrank ℝ E : ℝ) *
            ∫ x, ‖iteratedFDeriv ℝ n f x‖ ^ 2) := by
  let m := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let F := fun x => (f x : ℂ)
  have hf : Integrable f := (integrable_norm_iff hc.continuous.aestronglyMeasurable).mp
    (by simpa only [norm_iteratedFDeriv_zero] using hi 0 (Nat.zero_le _))
  have hF : Integrable F := hf.ofReal
  obtain ⟨hP, heq⟩ := slice_plancherel hF (by simpa only [F, Complex.norm_real] using h₂)
  simp only [F, Complex.norm_real] at heq
  have haxis (i : Fin m) := axis_energy_integral hc (hi n le_rfl) hn (b.norm_eq_one i)
  have hsum := integrable_finsetSum (f := fun i => axisEnergy f n (b i)) Finset.univ
    (fun i _ => (haxis i).1)
  have hmajor := (hP.add hsum).const_mul ((1 + (m : ℝ)) ^ n)
  have hW : Continuous (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hs).mul
      ((slice_fourier_continuous hF).norm.pow 2)
  have hpoint := sobolev_pointwise hsn hc hi b
  have hint := hmajor.mono' hW.aestronglyMeasurable (ae_of_all _ fun ξ =>
    (Real.norm_of_nonneg (show 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2 by positivity)).le.trans
      (hpoint ξ))
  refine ⟨hint, (integral_mono hint hmajor hpoint).trans ?_⟩
  rw [integral_const_mul, integral_add' hP hsum,
    integral_finsetSum (f := fun i => axisEnergy f n (b i)) _ (fun i _ => (haxis i).1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add heq.le ?_
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (haxis i).2)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle

end BoltzmannSoft
