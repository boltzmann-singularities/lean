module

public import BoltzmannBlowup.Fluid.Expansion.Jet

/-!
# Pointwise cancellation of the macroscopic terms

The equation at order ε⁻¹ follows from the stress and heat eigenvalues.
At order one, the traces of the third Hermite tensor cancel by the
momentum equation and differentiated incompressibility. This proves the
microscopic representation used in §2 (`sec:regular`, `eq:approx`).
Main results `Jet.Compatible.first_balance` and
`Jet.Compatible.second_balance`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open BoltzmannBlowup.Fluid.Regular

namespace Jet

variable {J : Jet}

/-- Applying the linearised operator to the non-quadratic-in-`lead`
part of the first correction cancels the transport of the leading mode. -/
theorem Compatible.linear_core (h : J.Compatible) :
    LinearAction J.core (fun v => -J.transportZero v) := by
  have h₁ := (((linear_const (J.p - ‖J.u‖ ^ 2 / 2)).add
    ((linear_quad h.div).scale (-2))).add
    ((linear_inner J.u).scale (-J.theta))).add (linear_form_heat J.dTheta)
  refine h₁.congr ?_ ?_
  · intro v
    unfold core
    ring
  · intro v
    unfold transportZero
    ring

/-- The square of the leading mode has temperate growth. -/
theorem leading_square_growth (J : Jet) :
    Function.HasTemperateGrowth (fun v => J.zeroth v ^ 2 / 2) := by
  simp only [div_eq_mul_inv]
  exact ((temperate_lead J.u J.theta).pow 2).mul (Function.HasTemperateGrowth.const _)

/-- Polynomial growth of the full first correction. -/
theorem Compatible.first_growth (h : J.Compatible) : Function.HasTemperateGrowth J.first :=
  J.leading_square_growth.add h.linear_core.growth

/-- Cancellation at order ε⁻¹. -/
theorem Compatible.first_balance (h : J.Compatible) (v : Vel) :
    lin J.first v =
      Γ (weighted J.zeroth) (weighted J.zeroth) v - sqrtM v * J.transportZero v := by
  unfold first
  rw [lin_add J.leading_square_growth h.linear_core.growth, h.linear_core.apply]
  unfold zeroth
  rw [gamma_lead, weighted, mul_neg, sub_eq_add_neg]

/-- The linear trace of the cubic mode includes the term that cancels
the transport of the kinetic pressure. -/
theorem Compatible.drift_trace (h : J.Compatible) (i : Idx) :
    traces J.drift i = -J.uTime i - J.dp i + ∑ j, J.u j * J.du j i := by
  have h₁ : (∑ j, J.drift i j j) = -J.uTime i - J.dp i := by
    simp only [drift, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [h.momentum i]
  have h₂ : (∑ j, J.drift j i j) = ∑ j, J.u j * J.du j i := by
    have hs (j : Idx) : J.ddu j i j = J.ddu j j i := h.symm j i j
    simp only [drift, hs, Finset.sum_sub_distrib, ← Finset.mul_sum, h.dDiv, mul_zero, sub_zero]
  have h₃ : (∑ j, J.drift j j i) = 0 := by
    simp only [drift, Finset.sum_sub_distrib, ← Finset.mul_sum, h.dDiv, h.div,
      mul_zero, sub_zero]
  rw [traces, h₁, h₂, h₃, add_zero]

private theorem drift_form (J : Jet) (i j : Idx) (v : Vel) :
    form (J.drift i j) v = ⟪v, J.u⟫ * J.du i j - 2 * form (J.ddu i j) v := by
  rw [← form_eq_inner]
  simp only [form, drift, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem drift_quad (J : Jet) (i : Idx) (v : Vel) :
    quad (J.drift i) v = ⟪v, J.u⟫ * form (J.du i) v - 2 * quad (J.ddu i) v := by
  simp only [quad, drift_form]
  rw [show form (J.du i) v = ∑ j, v j * J.du i j from rfl]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The cubic coefficient before taking traces. -/
theorem drift_triple (J : Jet) (v : Vel) :
    triple J.drift v = ⟪v, J.u⟫ * quad J.du v - 2 * triple J.ddu v := by
  simp only [triple, drift_quad]
  rw [show quad J.du v = ∑ i, v i * form (J.du i) v from rfl]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Sum of all three linear contractions. -/
theorem Compatible.trace_form (h : J.Compatible) (v : Vel) :
    form (traces J.drift) v =
      -J.timeZero v - form J.dp v + J.speedFlux v := by
  have hn : (∑ i, v i * ∑ j, J.u j * J.du j i) = J.speedFlux v := by
    simp only [speedFlux, form, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [form, h.drift_trace, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, hn]
  rfl

/-- Linear collision preimage of the full order-one microscopic error. -/
theorem Compatible.linear_second (h : J.Compatible) :
    LinearAction J.second (fun v =>
      J.timeZero v + J.transportFirst v - (J.thermalRemainder v + J.quadraticRemainder v)) := by
  have h₁ := (linear_dual_cubic J.drift).add ((linear_dual_quartic h.div).scale J.theta)
  refine h₁.congr (fun _ => rfl) ?_
  intro v
  rw [drift_triple, h.trace_form]
  unfold transportFirst zeroth lead transportZero thermalRemainder quadraticRemainder
  ring

/-- Cancellation at order one, up to the explicit cutoff error. -/
theorem Compatible.second_balance (h : J.Compatible) (v : Vel) :
    Γ sqrtM J.source₁ v =
      sqrtM v * (J.timeZero v + J.transportFirst v -
        (J.thermalRemainder v + J.quadraticRemainder v)) := by
  have h₁ := lin_scale (-2) J.second v
  rw [h.linear_second.apply, weighted] at h₁
  unfold source₁
  rw [lin] at h₁
  linarith only [h₁]

/-- The two leading collision terms of the scaled equation. -/
theorem Compatible.linear_profile (h : J.Compatible) (ε : ℝ) (v : Vel) :
    -2 * Γ sqrtM (J.profile ε) v =
      ε * (Γ (weighted J.zeroth) (weighted J.zeroth) v - sqrtM v * J.transportZero v) := by
  have h₀ : LinearAction J.zeroth (fun _ => 0) := linear_lead J.u J.theta
  change lin (fun w => J.zeroth w + ε * J.first w) v = _
  rw [lin_add (g := fun w => ε * J.first w) h₀.growth ((Function.HasTemperateGrowth.const ε).mul h.first_growth),
    h₀.apply, lin_scale, h.first_balance, weighted, mul_zero, zero_add]

/-- The complete approximate equation. Only the final remainder
requires a small norm in the comparison argument. -/
theorem Compatible.equation (h : J.Compatible) {ε : ℝ} (hε : 0 < ε) (v : Vel) :
    J.derivative ε v =
      ε⁻¹ * Γ (J.profile ε) (J.profile ε) v +
        2 * ε⁻¹ ^ 2 * Γ sqrtM (J.profile ε) v +
        Γ sqrtM J.source₁ v + Γ J.source₂ (J.source₃ ε) v + J.remainder ε v := by
  have hΓ : Γ (J.profile ε) (J.profile ε) v + ε * Γ J.source₂ (J.source₃ ε) v =
      Γ (weighted J.zeroth) (weighted J.zeroth) v :=
    gamma_remainder ε (temperate_lead J.u J.theta) h.first_growth v
  rw [derivative, remainder, weighted]
  field_simp
  linear_combination h.linear_profile ε v - ε * hΓ - ε ^ 2 * h.second_balance v

end Jet

end BoltzmannBlowup.Fluid.Expansion
