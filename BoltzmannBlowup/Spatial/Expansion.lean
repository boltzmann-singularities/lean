module

public import BoltzmannBlowup.Spatial.Limit
public import Mathlib.Tactic.Ring

/-!
# From the limiting profile to the derivative expansion

Use `eq:profile` (2.9) at zero velocity with F = f(1,0,0). The scale L
includes ε, the logarithmic power and the integral of the attenuation A.
The remaining coefficient is c = cⱼ^(1−q). Bounds on the value, frequency
and gain are analytic inputs. All three tolerances can shrink with the
gap between the centre and off-axis coefficients.

Main declarations `sample_derivative_error` and `parallel_expansion_of_sample_control`.
-/

@[expose] public section

open Set Filter Topology

namespace BoltzmannBlowup

/-- Equation on a sampled line, with quantitative relative errors. -/
def SampleControl (value slope F L c δ : ℝ) : Prop :=
  ∃ ν gain : ℝ, slope = gain - value * ν ∧
    |value - F| ≤ 2 * (δ * F) ∧ |ν - L * c| ≤ 2 * (δ * L) ∧
    |gain| ≤ δ * (F * L)

/-- The three errors give a bound in units of the leading scale F L. -/
theorem sample_derivative_error {value slope F L c δ : ℝ}
    (hF : 0 ≤ F) (hL : 0 ≤ L) (hc : |c| ≤ 1)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / 2)
    (h : SampleControl value slope F L c δ) :
    |slope + F * L * c| ≤ 7 * δ * (F * L) := by
  obtain ⟨ν, gain, eqn, hd, hn, hg⟩ := h
  have hv : |value| ≤ 2 * F := by
    have ht := abs_add_le (value - F) F
    rw [sub_add_cancel, abs_of_nonneg hF] at ht
    linarith only [ht, hd, mul_le_mul_of_nonneg_right hsmall hF]
  have hn' : |L * c - ν| ≤ 2 * (δ * L) := by
    rw [abs_sub_comm]
    exact hn
  have hc' : |L * c| ≤ L := by
    rw [abs_mul, abs_of_nonneg hL]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hL
  have h₁ : |value * (L * c - ν)| ≤ 2 * F * (2 * (δ * L)) := by
    rw [abs_mul]
    exact mul_le_mul hv hn' (abs_nonneg _) (by linarith only [hF])
  have h₂ : |(F - value) * (L * c)| ≤ 2 * (δ * F) * L := by
    rw [abs_mul, abs_sub_comm F value]
    exact mul_le_mul hd hc' (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hδ hF))
  rw [show slope + F * L * c =
    gain + value * (L * c - ν) + (F - value) * (L * c) by rw [eqn]; ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hg h₁)) h₂).trans ?_
  exact le_of_eq (by ring)

/-- A sufficient tolerance for all three stencils, uniform over all offsets
and times. Here k bounds the frequency scale L from below. No uniform
choice of the slab size as the amplitude d tends to zero is required. -/
theorem parallel_expansion_of_sample_control {u : ℝ → ℝ → ℝ} {m : ℕ}
    {b A B F k : ℝ} (hgap : B < A) (hA : |A| ≤ 1) (hB : |B| ≤ 1)
    (hF : 0 < F) (hk : 0 < k)
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ L : ℝ, k ≤ L ∧
      ∃ g : ℕ → ℝ → ℝ,
        (∀ j ≤ m, ∀ s ∈ Icc (1 - τ) (1 - τ / 2),
          HasDerivAt (lineSamples u b τ j) (g j s) s) ∧
        (∀ s ∈ Ioo (1 - τ) (1 - τ / 2),
          SampleControl (lineSamples u b τ 0 s) (g 0 s) F L A ((A - B) / 448)) ∧
        (∀ s ∈ Ioo (1 - τ) (1 - τ / 2), ∀ j : ℕ, 0 < j → j ≤ m →
          SampleControl (lineSamples u b τ j s) (g j s) F L B ((A - B) / 448))) :
    ParallelExpansion u m b A B := by
  have hδ : 0 ≤ (A - B) / 448 := by linarith only [hgap]
  have hsmall : (A - B) / 448 ≤ 1 / 2 := by
    linarith only [(abs_le.mp hA).2, (abs_le.mp hB).1]
  refine ⟨F * k, mul_pos hF hk, ?_⟩
  filter_upwards [h] with τ hτ
  obtain ⟨L, hL, g, hd, hc, ho⟩ := hτ
  have hL' := hk.le.trans hL
  refine ⟨F * L, 7 * ((A - B) / 448) * (F * L),
    mul_le_mul_of_nonneg_left hL hF.le, ?_, ?_, g, hd, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hδ) (mul_nonneg hF.le hL')
  · exact le_of_eq (by ring)
  · exact fun s hs => sample_derivative_error hF.le hL' hA hδ hsmall (hc s hs)
  · exact fun s hs j hj hj' =>
      sample_derivative_error hF.le hL' hB hδ hsmall (ho s hs j hj hj')

end BoltzmannBlowup
