module

public import BoltzmannBlowup.Fluid.Expansion.Contractions

/-!
# Collision identities for the contracted tensors

For §2 (`sec:regular`) we sum the eigenvalue and inverse formulae
against the arrays of fluid coefficients. The resulting identities
`linear_quad`, `linear_form_heat`, `linear_dual_cubic` and
`linear_dual_quartic` are pointwise in position and time.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- A divergence-free velocity gradient produces an eigenfunction. -/
theorem linear_quad {A : Table} (hA : ∑ i, A i i = 0) :
    LinearAction (quad A) (fun v => quad A v / 2) := by
  have h := LinearAction.sum Finset.univ fun i : Idx =>
    LinearAction.sum Finset.univ fun j : Idx =>
      (linear_quadratic (axis i) (axis j)).scale (A i j)
  refine h.congr ?_ ?_
  · intro v
    simp only [inner_axis, quad, form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro v
    have hs := stress_contract A v
    rw [hA, zero_mul, zero_div, sub_zero] at hs
    rw [← hs]
    simp only [dual₂, Finset.sum_div, mul_div_assoc]

/-- The gradient term of the thermal correction supplies the negative
of the transport of the thermal fluctuation. -/
theorem linear_form_heat (b : Row) :
    LinearAction (fun v => 3 * (1 - C v) * form b v) (fun v => -(C v * form b v)) := by
  have h := LinearAction.sum Finset.univ fun i : Idx =>
    (linear_shifted_heat (axis i)).scale (b i)
  refine h.congr ?_ ?_
  · intro v
    simp only [inner_axis, form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro v
    simp only [heat, inner_axis, form, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Invert the cubic mode and remove the three traces. -/
theorem linear_dual_cubic (B : Cube) :
    LinearAction (dual₃ inverseCubic B) (fun v => triple B v - form (traces B) v) := by
  have h := LinearAction.sum Finset.univ fun i : Idx =>
    LinearAction.sum Finset.univ fun j : Idx =>
      LinearAction.sum Finset.univ fun k : Idx =>
        (linear_inverse_cubic (axis i) (axis j) (axis k)).scale (B i j k)
  exact h.congr (fun _ => rfl) (hermite_contract B)

/-- Invert the fourth-order term for trace-free coefficients. -/
theorem linear_dual_quartic {A : Table} (hA : ∑ i, A i i = 0) :
    LinearAction (dual₂ inverseQuartic A) (fun v => (C v - 1) * quad A v) := by
  have h := LinearAction.sum Finset.univ fun i : Idx =>
    LinearAction.sum Finset.univ fun j : Idx =>
      (linear_inverse_quartic (axis i) (axis j)).scale (A i j)
  exact h.congr (fun _ => rfl) (quartic_contract hA)

end BoltzmannBlowup.Fluid.Expansion
