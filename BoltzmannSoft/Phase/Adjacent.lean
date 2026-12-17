module

public import BoltzmannSoft.Phase.Integer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation of the integer estimates at the shell frequency

For §2.4 of Theorem 1 (`theo:main`), `adjacent_bound` interpolates
two successive integer bounds. Dividing by D² first reduces the
argument to the elementary inequality xˢ ≤ xʲ + xʲ⁺¹ when j ≤ s ≤ j+1.
The result has the precise power D^(2s), with constants independent
of D and the velocity radius.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter
open scoped FourierTransform

namespace BoltzmannSoft.Helmholtz

/-- Interpolation of frequency powers, normalised at the crossover D². -/
theorem adjacent_point {s x D : ℝ} {j : ℕ} (hl : (j : ℝ) ≤ s)
    (hu : s ≤ (j+1 : ℕ)) (hx : 0 < x) (hD : 0 < D) :
    x ^ s ≤ D ^ (2 * s) * (x ^ j / D ^ (2*j) + x ^ (j+1) / D ^ (2*(j+1))) := by
  have h : (x / D ^ 2) ^ s ≤ (x / D ^ 2) ^ j + (x / D ^ 2) ^ (j+1) := by
    rcases le_total (x / D ^ 2) 1 with hb | hb
    · refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) hb hl).trans ?_
      rw [Real.rpow_natCast]
      exact le_add_of_nonneg_right (by positivity)
    · refine (Real.rpow_le_rpow_of_exponent_le hb hu).trans ?_
      rw [Real.rpow_natCast]
      exact le_add_of_nonneg_left (by positivity)
  rw [Real.div_rpow hx.le (by positivity : 0 ≤ D ^ 2), ← Real.rpow_ofNat D 2,
    ← Real.rpow_mul hD.le, div_pow, div_pow, Real.rpow_ofNat, ← pow_mul, ← pow_mul] at h
  exact (div_le_iff₀' (by positivity)).mp h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : E → ℂ}

/-- The integrand of the squared H^s norm in Euclidean Fourier coordinates. -/
def energy (s : ℝ) (F : E → ℂ) (ξ : E) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2

/-- The squared energy is pointwise nonnegative. -/
theorem energy_nonneg (s : ℝ) (F : E → ℂ) (ξ : E) : 0 ≤ energy s F ξ := by
  unfold energy
  positivity

/-- The classical transform of an integrable field gives a measurable
energy at any real order. -/
theorem energy_measurable (s : ℝ) (hi : Integrable F) : Measurable (energy s F) := by
  have h := slice_fourier_continuous hi
  unfold energy
  fun_prop

/-- Removing the real power notation at integer orders. -/
theorem energy_nat (j : ℕ) (F : E → ℂ) :
    energy j F = fun ξ => (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2 := by
  funext ξ
  rw [energy, Real.rpow_natCast]

/-- Interpolation using exactly the two indicated integer norms.
The coefficient W can incorporate the shell mass, B(R) and R⁻². -/
theorem adjacent_bound {j : ℕ} {s D C₀ C₁ W : ℝ}
    (hl : (j : ℝ) ≤ s) (hu : s ≤ (j+1 : ℕ)) (hD : 0 < D)
    (hi : Integrable F)
    (h₀ : Integrable (energy j F) ∧
      (∫ ξ, energy j F ξ) ≤ C₀ * W * D ^ (2*j))
    (h₁ : Integrable (energy (j+1 : ℕ) F) ∧
      (∫ ξ, energy (j+1 : ℕ) F ξ) ≤ C₁ * W * D ^ (2*(j+1))) :
    Integrable (energy s F) ∧ (∫ ξ, energy s F ξ) ≤ (C₀+C₁) * W * D ^ (2*s) := by
  let g := fun ξ => D ^ (2*s) * (energy j F ξ / D ^ (2*j) +
    energy (j+1 : ℕ) F ξ / D ^ (2*(j+1)))
  have hg : Integrable g :=
    ((h₀.1.div_const _).add (h₁.1.div_const _)).const_mul _
  have hp (ξ : E) : energy s F ξ ≤ g ξ := by
    unfold g
    rw [energy_nat, energy_nat, energy]
    exact (mul_le_mul_of_nonneg_right (adjacent_point hl hu (by positivity) hD)
      (sq_nonneg _)).trans_eq (by ring)
  have he : Integrable (energy s F) := hg.mono'
    (energy_measurable _ hi).aestronglyMeasurable (ae_of_all _ fun ξ =>
      (Real.norm_of_nonneg (energy_nonneg _ _ _)).le.trans (hp ξ))
  refine ⟨he,(integral_mono he hg hp).trans ?_⟩
  unfold g
  rw [integral_const_mul, integral_add (h₀.1.div_const _) (h₁.1.div_const _),
    integral_div, integral_div, mul_comm ((C₀+C₁)*W), add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((div_le_iff₀ (by positivity)).mpr h₀.2) ((div_le_iff₀ (by positivity)).mpr h₁.2))
    (by positivity)

end BoltzmannSoft.Helmholtz
