module

public import Landau.Conservation.RegularBounds

/-!
# Integration by parts in one incoming velocity

Section 4.1, weak form of (1.1) (`eq:Landau`). Fix the other velocity
w and a collision invariant ψ. The vector field used below is

`Kδ(v−w) (ψ ∇h − h ∇ψ) − (div Kδ)(v−w) ψ h`.

Its three components and their respective derivatives are integrable.
`integral_divergence_zero` establishes the boundary-free integration by
parts before any exchange of velocity integrals.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Conservation

/-- A component of the vector ψ ∇h − h ∇ψ. -/
def transfer (p : Invariant) (h : Vel → ℝ) (j : Fin 3) (v : Vel) : ℝ :=
  p.test v * first h j v - p.grad j v * h v

/-- A coordinate derivative of the preceding vector. -/
def dTransfer (p : Invariant) (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  p.grad i v * first h j v + p.test v * second h i j v -
    ((if j = i then p.curvature else 0) * h v + p.grad j v * first h i v)

/-- A coordinate derivative of ψ h. -/
def dTestProduct (p : Invariant) (h : Vel → ℝ) (i : Fin 3) (v : Vel) : ℝ :=
  p.grad i v * h v + p.test v * first h i v

/-- Component i of the velocity flux with fixed partner w. -/
def flux (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (w : Vel) (i : Fin 3) (v : Vel) : ℝ :=
  (∑ j, reg δ i j (v - w) * transfer p h j v) -
    drift δ i (v - w) * (p.test v * h v)

/-- The derivative of the i-th flux component in the i-th direction. -/
def dFlux (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (w : Vel) (i : Fin 3) (v : Vel) : ℝ :=
  (∑ j, (dReg δ i j (v - w) * transfer p h j v +
    reg δ i j (v - w) * dTransfer p h i j v)) -
    (dDrift δ i (v - w) * (p.test v * h v) + drift δ i (v - w) * dTestProduct p h i v)

namespace Slice

variable {h : Vel → ℝ} {δ : ℝ} (hh : Slice h)
include hh

/-- Product rule for the antisymmetric combination of test and gradient. -/
theorem hasPartial_transfer (p : Invariant) (i j : Fin 3) (v : Vel) :
    HasPartial i v (transfer p h j) (dTransfer p h i j v) :=
  ((p.hasPartial_test i v).mul (hasPartial_second hh.smooth i j v)).sub
    ((p.hasPartial_grad i j v).mul (hasPartial_first hh.smooth i v))

/-- Product rule in the i-th coordinate for the regularised flux. -/
theorem hasPartial_flux (hδ : 0 < δ) (p : Invariant) (w : Vel) (i : Fin 3) (v : Vel) :
    HasPartial i v (flux δ p h w i) (dFlux δ p h w i v) := by
  have he (j : Fin 3) := ((hasPartial_reg hδ i j (v - w)).shift (v := v) w).mul
    (hh.hasPartial_transfer p i j v)
  exact (HasPartial.sum (F := fun j u => reg δ i j (u - w) * transfer p h j u) he).sub
    (((hasPartial_drift hδ i (v - w)).shift (v := v) w).mul
      ((p.hasPartial_test i v).mul (hasPartial_first hh.smooth i v)))

/-- An invariant times the gradient minus the corresponding reversed product
retains integrable velocity decay. -/
theorem decay_transfer (p : Invariant) (j : Fin 3) : Decays (transfer p h j) :=
  ((hh.first j).test p).sub (hh.value.grad p j)

/-- Differentiating the antisymmetric combination still gives integrable decay. -/
theorem decay_dTransfer (p : Invariant) (i j : Fin 3) : Decays (dTransfer p h i j) :=
  (((hh.first j).grad p i).add ((hh.second i j).test p)).sub
    ((hh.value.decays.const_mul (if j = i then p.curvature else 0)).add ((hh.first i).grad p j))

/-- Absolute integrability of each flux component. -/
theorem integrable_flux (hδ : 0 < δ) (p : Invariant) (w : Vel) (i : Fin 3) :
    Integrable (flux δ p h w i) := by
  have h₁ : Decays (fun v => ∑ j, reg δ i j (v - w) * transfer p h j v) :=
    Decays.sum (F := fun j v => reg δ i j (v - w) * transfer p h j v)
      (fun j => (hh.decay_transfer p j).coeff_mul ((bounded_reg hδ i j).shift w))
  exact (h₁.sub ((hh.value.test p).coeff_mul ((bounded_drift hδ i).shift w))).integrable

/-- Absolute integrability also holds for each coordinate derivative. -/
theorem integrable_dFlux (hδ : 0 < δ) (p : Invariant) (w : Vel) (i : Fin 3) :
    Integrable (dFlux δ p h w i) := by
  let F := fun j v => dReg δ i j (v - w) * transfer p h j v +
    reg δ i j (v - w) * dTransfer p h i j v
  have h₁ (j : Fin 3) : Decays (F j) :=
    ((hh.decay_transfer p j).coeff_mul ((bounded_dReg hδ i j).shift w)).add
      ((hh.decay_dTransfer p i j).coeff_mul ((bounded_reg hδ i j).shift w))
  have h₂ : Decays (dTestProduct p h i) := (hh.value.grad p i).add ((hh.first i).test p)
  exact ((Decays.sum h₁).sub (((hh.value.test p).coeff_mul ((bounded_dDrift hδ i).shift w)).add
    (h₂.coeff_mul ((bounded_drift hδ i).shift w)))).integrable

/-- The integral of the divergence over velocity space is zero. -/
theorem integral_divergence_zero (hδ : 0 < δ) (p : Invariant) (w : Vel) :
    (∫ v, ∑ i, dFlux δ p h w i v) = 0 := by
  rw [integral_finsetSum _ (fun i _ => hh.integrable_dFlux hδ p w i)]
  exact Finset.sum_eq_zero fun i _ => integral_partial_zero (hh.integrable_flux hδ p w i)
    (hh.integrable_dFlux hδ p w i) (hh.hasPartial_flux hδ p w i)

end Slice
end Landau.Conservation
