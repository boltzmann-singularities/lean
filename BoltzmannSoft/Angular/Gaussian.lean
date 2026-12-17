module

public import BoltzmannSoft.Angular.Critical
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian cutoff in the borderline integral

Section 2.2, `eq:log` (2.6). In `gaussian_bound` the profile and the speed factor
contribute a logarithmic tail at infinity. Split at radius 2 and the Gaussian
scale 1/τ. Dilation cancels the critical power in the exterior, and the middle
annulus is evaluated exactly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Metric

namespace BoltzmannSoft.Critical

variable {n : ℕ}
local notation "E" => Isotropy.Space n

private theorem gaussian_scale {τ c : ℝ} (ht : 0 < τ) (hc : 0 < c) :
    Integrable (fun u : E => τ ^ n * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) ∧
      (∫ u : E, τ ^ n * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) = ∫ u : E, exp (-c * ‖u‖ ^ 2) := by
  let g : E → ℝ := fun u => exp (-c * ‖u‖ ^ 2)
  have hi : Integrable g := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := (c : ℂ)) hc 0 (0 : E)
    simpa only [g, Complex.norm_exp, zero_mul, add_zero,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      using h.norm
  have he (u : E) : exp (-c * τ ^ 2 * ‖u‖ ^ 2) = g (τ • u) := by
    rw [show g (τ • u) = exp (-c * ‖τ • u‖ ^ 2) from rfl,
      norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_assoc]
  simp only [he]
  refine ⟨((integrable_comp_smul_iff volume g ht.ne').mpr hi).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g τ (hR := ht.le),
    show Module.finrank ℝ E = n by simp [Isotropy.Space], smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]

variable {W G : Isotropy.Space n → ℝ}

private theorem dominate (hW : ∀ u, 0 ≤ W u) (hG : ∀ u, 0 ≤ G u)
    (h₀ : ∀ u, ‖u‖ < 2 → W u ≤ G u)
    (h₁ : ∀ u R, ‖u‖ ∈ Icc 2 R → W u ≤ annulus n R ‖u‖)
    (h₂ : ∀ u, 0 < ‖u‖ → W u ≤ 1 / ‖u‖ ^ n)
    {τ c : ℝ} (ht : 0 < τ) (hc : 0 < c) (u : E) :
    W u * exp (-c * τ ^ 2 * ‖u‖ ^ 2) ≤
      G u + annulus n τ⁻¹ ‖u‖ + τ ^ n * exp (-c * τ ^ 2 * ‖u‖ ^ 2) := by
  have he : exp (-c * τ ^ 2 * ‖u‖ ^ 2) ≤ 1 :=
    exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hn := annulus_nonneg (n := n) τ⁻¹ ‖u‖
  have hW' := mul_le_of_le_one_right (hW u) he
  by_cases h : ‖u‖ < 2
  · exact hW'.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (h₀ u h) hn)
      (by positivity))
  by_cases h' : ‖u‖ ≤ τ⁻¹
  · exact hW'.trans (le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (hG u) (h₁ u _ ⟨le_of_not_gt h, h'⟩)) (by positivity))
  refine le_add_of_nonneg_of_le (add_nonneg (hG u) hn) (mul_le_mul_of_nonneg_right ?_
    (exp_pos _).le)
  have hp := inv_pos.mpr ht
  refine (h₂ _ (hp.trans (lt_of_not_ge h'))).trans ?_
  have hR := one_div_le_one_div_of_le (pow_pos hp n)
    (pow_le_pow_left₀ hp.le (le_of_not_ge h') n)
  simpa only [inv_pow, one_div, inv_inv] using hR

/-- A critical radial tail in dimension n with an integrable local majorant
gives the same logarithmic growth regardless of dimension. -/
theorem gaussian_bound [NeZero n]
    (hm : Measurable W) (hW : ∀ u, 0 ≤ W u) (hG : ∀ u, 0 ≤ G u) (hi : Integrable G)
    (h₀ : ∀ u, ‖u‖ < 2 → W u ≤ G u)
    (h₁ : ∀ u R, ‖u‖ ∈ Icc 2 R → W u ≤ annulus n R ‖u‖)
    (h₂ : ∀ u, 0 < ‖u‖ → W u ≤ 1 / ‖u‖ ^ n) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      Integrable (fun u : E => W u * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) ∧
      (∫ u : E, W u * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) ≤
        C * (1 + (log τ⁻¹) ^ (1 - 9 / 10 : ℝ)) := by
  let A := ∫ u, G u
  let B := ∫ u : E, exp (-c * ‖u‖ ^ 2)
  have ha : 0 ≤ A := integral_nonneg hG
  have hb : 0 ≤ B := integral_nonneg (fun _ => (exp_pos _).le)
  have hS := area_nonneg n
  refine ⟨A + B + 10 * area n + 1, by positivity, fun τ ht hu => ?_⟩
  have hinv : 1 ≤ τ⁻¹ := (one_le_inv₀ ht).mpr hu
  obtain ⟨hj, hR⟩ := annulus_bound (n := n) hinv
  obtain ⟨hg, hGauss⟩ := gaussian_scale (n := n) ht hc
  have hdom := (hi.add hj).add hg
  have hfM : Measurable (fun u : E => W u * exp (-c * τ ^ 2 * ‖u‖ ^ 2)) :=
    hm.mul (by fun_prop)
  have h := dominate hW hG h₀ h₁ h₂ ht hc
  have hf := hdom.mono' hfM.aestronglyMeasurable (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW u) (exp_pos _).le)]
    exact h u)
  refine ⟨hf, (integral_mono hf hdom h).trans ?_⟩
  simp only [Pi.add_apply]
  have hij : Integrable (fun u : E => G u + annulus n τ⁻¹ ‖u‖) := hi.add hj
  rw [integral_add hij hg, integral_add hi hj, hGauss]
  have hL := Real.rpow_nonneg (log_nonneg hinv) (1 - 9 / 10)
  change A + _ + B ≤ _
  linarith only [hR, mul_nonneg (add_nonneg ha hb) hL, hS, hL]

end BoltzmannSoft.Critical
