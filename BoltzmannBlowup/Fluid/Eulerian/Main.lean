module

public import BoltzmannBlowup.Fluid.Eulerian.Collision
public import BoltzmannBlowup.Fluid.Eulerian.Continuity
public import BoltzmannBlowup.Fluid.LerayEntropy.Unscaled

/-!
# Eulerian Boltzmann equation for the rescaled gas and the solution families

In §1, after `eq:BE` (1.1), the manuscript changes units by replacing
F with the gas (t,x,v) ↦ F(ε²t,εx,v). This is `toUnit ε F` in Lean.
Theorems `ClassicalSolution.unscaled_pde` and
`ClassicalSolution.unscaled_pde_zero` give its equation with both
coefficients equal to one. For Theorem 1 (`th:main`), `PreparedFamily.pde`
applies before the focus and `SmoothThrough.pde` also applies at the
focus for the smooth comparison.
-/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

variable {ε T t : ℝ} {F : Gas}

namespace ClassicalSolution

/-- Eulerian equation for F(ε²t,εx,v) on its entire half-open slab. -/
theorem unscaled_pdeWithin (hf : ClassicalSolution ε T F) (hε : 0 < ε)
    (ht : t ∈ Ico 0 (T / ε^2)) (x v : Vel) :
    derivWithin (fun s => toUnit ε F s x v) (Ico 0 (T / ε^2)) t +
      ⟪v, gradient (fun y => toUnit ε F t y v) x⟫ =
        Q (toUnit ε F t x) (toUnit ε F t x) v := by
  simpa only [one_pow, inv_one, one_mul] using (hf.unscaled hε).pdeWithin ht x v

/-- Time derivative of the unscaled gas at each interior time. -/
theorem unscaled_hasDerivAt_time (hf : ClassicalSolution ε T F) (hε : 0 < ε)
    (ht : t ∈ Ioo 0 (T / ε^2)) (x v : Vel) :
    HasDerivAt (fun s => toUnit ε F s x v)
      (Q (toUnit ε F t x) (toUnit ε F t x) v -
        ⟪v, gradient (fun y => toUnit ε F t y v) x⟫) t := by
  simpa only [one_pow, inv_one, one_mul] using (hf.unscaled hε).hasDerivAt_time ht x v

/-- Right derivative of the unscaled gas at the initial time. -/
theorem unscaled_hasDerivWithinAt_zero (hf : ClassicalSolution ε T F) (hε : 0 < ε)
    (hT : 0 < T) (x v : Vel) :
    HasDerivWithinAt (fun s => toUnit ε F s x v)
      (Q (toUnit ε F 0 x) (toUnit ε F 0 x) v -
        ⟪v, gradient (fun y => toUnit ε F 0 y v) x⟫) (Ici 0) 0 := by
  simpa only [one_pow, inv_one, one_mul] using
    (hf.unscaled hε).hasDerivWithinAt_zero (div_pos hT (pow_pos hε 2)) x v

/-- The unscaled Boltzmann equation at every 0 < t < T/ε². -/
theorem unscaled_pde (hf : ClassicalSolution ε T F) (hε : 0 < ε)
    (ht : t ∈ Ioo 0 (T / ε^2)) (x v : Vel) :
    deriv (fun s => toUnit ε F s x v) t + ⟪v, gradient (fun y => toUnit ε F t y v) x⟫ =
      Q (toUnit ε F t x) (toUnit ε F t x) v := by
  rw [(hf.unscaled_hasDerivAt_time hε ht x v).deriv, sub_add_cancel]

/-- The unscaled Boltzmann equation with the initial right derivative. -/
theorem unscaled_pde_zero (hf : ClassicalSolution ε T F) (hε : 0 < ε)
    (hT : 0 < T) (x v : Vel) :
    derivWithin (fun s => toUnit ε F s x v) (Ici 0) 0 +
      ⟪v, gradient (fun y => toUnit ε F 0 y v) x⟫ =
        Q (toUnit ε F 0 x) (toUnit ε F 0 x) v := by
  rw [(hf.unscaled_hasDerivWithinAt_zero hε hT x v).derivWithin (uniqueDiffWithinAt_Ici _),
    sub_add_cancel]

end ClassicalSolution

/-- For the comparison solution in Theorem 1, the Eulerian equation holds
with a two-sided time derivative even at the prescribed focus. -/
theorem SmoothThrough.pde (hf : SmoothThrough ε T F) (ht : t ∈ Ioc 0 T) (x v : Vel) :
    deriv (fun s => F s x v) t + ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫ =
      (ε^2)⁻¹ * Q (F t x) (F t x) v := by
  obtain ⟨U,hU,hu,_⟩ := hf
  exact hu.pde ⟨ht.1,ht.2.trans_lt hU⟩ x v

variable {e : ℕ → ℝ} {G : ℕ → Gas} {u : Field}

/-- The scaled Eulerian equation for each gas of any prepared family in
Theorem 1 at every interior time. -/
theorem PreparedFamily.pde (hf : PreparedFamily e T u G) (n : ℕ) (ht : t ∈ Ioo 0 T)
    (x v : Vel) :
    deriv (fun s => G n s x v) t + (e n)⁻¹ * ⟪v, gradient (fun y => G n t y v) x⟫ =
      ((e n)^2)⁻¹ * Q (G n t x) (G n t x) v :=
  (hf.solution n).pde ht x v

/-- Initial right-derivative equation for each gas of a prepared family. -/
theorem PreparedFamily.pde_zero (hf : PreparedFamily e T u G) (n : ℕ) (hT : 0 < T)
    (x v : Vel) :
    derivWithin (fun s => G n s x v) (Ici 0) 0 +
      (e n)⁻¹ * ⟪v, gradient (fun y => G n 0 y v) x⟫ =
        ((e n)^2)⁻¹ * Q (G n 0 x) (G n 0 x) v :=
  (hf.solution n).pde_zero hT x v

end BoltzmannBlowup.Fluid
