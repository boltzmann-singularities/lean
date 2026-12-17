module

public import Landau.Conservation.Flux

/-!
# Divergence identity for the regularised weak form

Section 4.1, weak form of (1.1) (`eq:Landau`). The symmetric matrix
annihilates the antisymmetric part of the differentiated transfer.
The other terms give a source of mass 8π and the coefficient
`weakCoeff`, which cancels under exchange of the incoming velocities.
-/

@[expose] public section
noncomputable section

namespace Landau.Conservation

/-- Contraction of the regularised matrix with the Hessian at v. -/
def regHess (δ : ℝ) (h : Vel → ℝ) (v w : Vel) : ℝ :=
  ∑ i, ∑ j, reg δ i j (v - w) * second h i j v

private theorem mixed_cancel (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (v w : Vel) :
    ∑ i, ∑ j, reg δ i j (v - w) *
        (p.grad i v * first h j v - p.grad j v * first h i v) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [reg_comm δ i j]

private theorem contract_dTransfer (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (v w : Vel) :
    ∑ i, ∑ j, reg δ i j (v - w) * dTransfer p h i j v =
      p.test v * regHess δ h v w - p.curvature * (∑ i, reg δ i i (v - w)) * h v := by
  have he (i j : Fin 3) :
      reg δ i j (v - w) * dTransfer p h i j v =
        reg δ i j (v - w) * (p.grad i v * first h j v - p.grad j v * first h i v) +
        p.test v * (reg δ i j (v - w) * second h i j v) -
        (if j = i then p.curvature * reg δ i j (v - w) * h v else 0) := by
    unfold dTransfer
    split <;> ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [mixed_cancel, zero_add]
  simp [regHess, Finset.mul_sum, Finset.sum_mul]

private theorem contract_dReg (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (v w : Vel) :
    ∑ i, ∑ j, dReg δ i j (v - w) * transfer p h j v =
      ∑ j, drift δ j (v - w) * transfer p h j v := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_dReg]

private theorem contract_drift (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (v w : Vel) :
    (∑ i, drift δ i (v - w) * transfer p h i v) -
      (∑ i, drift δ i (v - w) * dTestProduct p h i v) =
      -2 * (∑ i, drift δ i (v - w) * p.grad i v) * h v := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold transfer dTestProduct
  ring

/-- Two integrations by parts in pointwise divergence form. -/
theorem divergence_eq {δ : ℝ} (hδ : 0 < δ) (p : Invariant) (h : Vel → ℝ) (v w : Vel) :
    ∑ i, dFlux δ p h w i v =
      p.test v * regHess δ h v w + source δ (v - w) * (p.test v * h v) -
        weakCoeff δ p v w * h v := by
  simp only [dFlux, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [contract_dTransfer, contract_dReg, ← Finset.sum_mul, sum_dDrift hδ,
    show ∀ a b c d : ℝ, (a + b) - (c + d) = b - c + (a - d) by intros; ring,
    contract_drift, weakCoeff]
  ring

end Landau.Conservation
