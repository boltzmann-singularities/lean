module

public import BoltzmannBlowup.Fluid.ExactRegular.Basic

/-!
# Gaussian tails for the perturbation construction

The initial local Maxwellian of `sec:regular` may be colder than the
homogeneous equilibrium. Its evolved lower bound from `eq:background`
can be encoded with a single small parameter controlling the amplitude
and width of the Gaussian. This lets the exact preparation enter the
same perturbation construction as the quadratic one.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular

/-- A lower envelope with separate amplitude and exponent dominates a
Gaussian in the one-parameter family used in the loss estimates. -/
theorem gaussian_tail {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d > (0:ℝ), ∀ v, d * thermalTail d v ≤ c * Real.exp (-C * bracket v ^ 2) := by
  let A := (2 * Real.pi)^(-(3:ℝ)/2)
  have hA : 0 < A := by unfold A; positivity
  let d := min (c * Real.exp (-C) / A) C⁻¹
  have hd : 0 < d := by unfold d; positivity
  have ha : d * A ≤ c * Real.exp (-C) := (le_div_iff₀ hA).mp (min_le_left _ _)
  have hw : C ≤ d⁻¹ := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le hd
      (show d ≤ C⁻¹ from min_le_right _ _)
  refine ⟨d,hd,fun v => ?_⟩
  have hv := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖v‖)
  have he : -(‖v‖^2)/2 + -(‖v‖^2/d) ≤ -C * ‖v‖^2 := by
    rw [div_eq_mul_inv (‖v‖^2) d]
    linarith only [hv,sq_nonneg ‖v‖]
  rw [thermalTail,M,mul_assoc ((2 * Real.pi)^(-(3:ℝ)/2)),← Real.exp_add,
    ← mul_assoc,bracket_sq, mul_add,mul_one,Real.exp_add (-C),← mul_assoc c]
  exact mul_le_mul ha (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)

/-- The gas from the transported scalar and exact Maxwellian initial
data satisfies every regularity requirement of the later construction. -/
theorem RegularGas.toRegularFamily {ε S : ℝ} {G : ℝ → Gas} (h : RegularGas ε S G) :
    RegularFamily ε S G := by
  refine ⟨h.smooth,h.phase,h.flow,?_,h.positive,h.velocity,h.decay,h.spatial,h.dependence 8⟩
  obtain ⟨c,C,hc,hC,hb⟩ := h.gaussian
  obtain ⟨d,hd,htail⟩ := gaussian_tail hc hC
  refine ⟨d,C,hd,hC,fun a ha t ht x v => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb a ha t ht x v
  exact ⟨(htail v).trans h₁,h₂⟩

end BoltzmannBlowup.Fluid.Thermal
