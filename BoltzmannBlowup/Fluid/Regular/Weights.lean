module

public import BoltzmannBlowup.Fluid.Regular.Classical

/-!
# Polynomial parameter norms and Gaussian lower bound

The velocity norm of degree eight used in the perturbation argument
implies continuity in every polynomially weighted velocity norm in
`sec:regular`. In fact the differences are small with arbitrary full
phase weights, by interpolation with the uniform bounds on the departure
from equilibrium. We also state the Gaussian part of `eq:background`
using the velocity bracket.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S : ℝ} {G : ℝ → Gas}

/-- The uniform Gaussian lower bound on the whole slab, written
in terms of the velocity bracket as in `eq:background`. -/
theorem RegularFamily.gaussian_lower (h : RegularFamily ε S G) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x v,
      c * Real.exp (-C * bracket v ^ 2) ≤ G a t x v := by
  obtain ⟨c,_,hc,_,hb⟩ := h.gaussian
  refine ⟨c * (2 * Real.pi)^(-(3:ℝ)/2),1/2+c⁻¹,by positivity,by positivity,
    fun a ha t ht x v => ?_⟩
  refine le_trans ?_ (hb a ha t ht x v).1
  rw [thermalTail,M,mul_assoc ((2 * Real.pi)^(-(3:ℝ)/2)),← Real.exp_add,
    ← mul_assoc,bracket_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,div_eq_mul_inv (‖v‖^2) c]
  linarith only [inv_pos.mpr hc]

/-- Dependence on the temperature parameter with an arbitrary phase
weight on the difference of the densities. -/
theorem RegularFamily.phase_dependence (h : RegularFamily ε S G)
    (k : ℕ) (a : ℝ) (ha : a ∈ parameters ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[parameters ε] a, ∀ t ∈ Icc 0 S, ∀ x v,
      (1+‖(x,v)‖)^k * |G b t x v - G a t x v| ≤ δ := by
  obtain ⟨C,hC,hc⟩ := h.decay 0 (k+k)
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hc
  filter_upwards [self_mem_nhdsWithin,h.dependence a ha (δ^2/(2*C+1))
    (by positivity)] with b hb hd t ht x v
  have h₁ : |G b t x v - G a t x v| ≤ δ^2/(2*C+1) := by
    have hV : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hV)).trans (hd t ht x v)
  have h₂ : (1+‖(x,v)‖)^(k+k) * |G b t x v - G a t x v| ≤ 2*C+1 := by
    have h₀ : |G b t x v - G a t x v| ≤
        |G b t x v - M v| + |G a t x v - M v| := by
      simpa only [sub_sub_sub_cancel_right] using
        abs_sub (G b t x v - M v) (G a t x v - M v)
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ?_
    rw [mul_add,two_mul]
    exact (add_le_add (hc b hb t ht (x,v)) (hc a ha t ht (x,v))).trans
      (le_add_of_nonneg_right zero_le_one)
  have h₃ := mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity : 2*C+1 ≠ 0),pow_add] at h₃
  rw [← sq_le_sq₀ (by positivity) hδ.le]
  exact le_trans (le_of_eq (by ring)) h₃

/-- Continuity of the regular gas in each velocity norm with a fixed
nonnegative integral degree. -/
theorem RegularFamily.dependence_all (h : RegularFamily ε S G)
    (k : ℕ) (a : ℝ) (ha : a ∈ parameters ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[parameters ε] a, ∀ t ∈ Icc 0 S, ∀ x v,
      bracket v ^ k * |G b t x v - G a t x v| ≤ δ := by
  filter_upwards [h.phase_dependence k a ha δ hδ] with b hb t ht x v
  have hv := (bracket_le_linear v).trans (add_le_add_right (norm_snd_le (x,v)) 1)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le hv k)
    (abs_nonneg _)).trans (hb t ht x v)

end BoltzmannBlowup.Fluid.Regular
