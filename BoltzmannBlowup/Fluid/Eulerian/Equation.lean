module

public import BoltzmannBlowup.Fluid.Eulerian.Chain

/-!
# Pointwise Boltzmann equation at a fixed position

In §1, equation (1.1) (`eq:BE`) uses the time derivative at fixed
position. The structure `ClassicalSolution` gives the derivative on
each free flight. Here `ClassicalSolution.pde` gives (1.1) at interior
times, and `ClassicalSolution.pde_zero` gives its right-hand version at
time zero. The corresponding derivative witnesses certify existence
of the time and space derivatives in these formulae.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.ClassicalSolution

variable {ε T t : ℝ} {F : Gas}

/-- The spatial gradient exists in the full space, even at time zero. -/
theorem hasGradientAt_space (hf : ClassicalSolution ε T F) (ht : t ∈ Ico 0 T) (x v : Vel) :
    HasGradientAt (fun y => F t y v) (gradient (fun y => F t y v) x) x := by
  have hd : ContDiff ℝ ∞ (fun y => F t y v) :=
    (hf.smooth t ht).comp (f := fun y => (y,v)) (by fun_prop)
  exact (hd.differentiable (by simp) x).hasGradientAt

/-- Scaled Boltzmann equation in Eulerian form throughout the half-open slab. -/
theorem pdeWithin (hf : ClassicalSolution ε T F) (ht : t ∈ Ico 0 T) (x v : Vel) :
    derivWithin (fun s => F s x v) (Ico 0 T) t + ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫ =
      (ε^2)⁻¹ * Q (F t x) (F t x) v :=
  (Eulerian.characteristic_iff hf.joint ε).mp hf.equation t ht x v

/-- The time derivative at a fixed phase point exists within the slab and
is the collision rate minus the streaming term. -/
theorem hasDerivWithinAt_time (hf : ClassicalSolution ε T F) (ht : t ∈ Ico 0 T) (x v : Vel) :
    HasDerivWithinAt (fun s => F s x v)
      ((ε^2)⁻¹ * Q (F t x) (F t x) v - ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫)
      (Ico 0 T) t := by
  have hd := (hf.joint.differentiableOn one_ne_zero (t,x,v) ⟨ht,mem_univ _⟩).hasFDerivWithinAt
  have h := Eulerian.time_of_joint hd
  exact h.congr_deriv ((h.derivWithin (uniqueDiffOn_Ico 0 T t ht)).symm.trans
    (eq_sub_of_add_eq (hf.pdeWithin ht x v)))

/-- Ordinary time derivative at each fixed phase point at an interior time. -/
theorem hasDerivAt_time (hf : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    HasDerivAt (fun s => F s x v)
      ((ε^2)⁻¹ * Q (F t x) (F t x) v - ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫) t :=
  (hf.hasDerivWithinAt_time ⟨ht.1.le,ht.2⟩ x v).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

/-- Initial right time derivative. No values at negative times are used. -/
theorem hasDerivWithinAt_zero (hf : ClassicalSolution ε T F) (hT : 0 < T) (x v : Vel) :
    HasDerivWithinAt (fun s => F s x v)
      ((ε^2)⁻¹ * Q (F 0 x) (F 0 x) v - ε⁻¹ * ⟪v, gradient (fun y => F 0 y v) x⟫)
      (Ici 0) 0 :=
  (hf.hasDerivWithinAt_time ⟨le_rfl,hT⟩ x v).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)

/-- Equation (1.1) with the ordinary partial time derivative at every
interior time and every position and velocity. -/
theorem pde (hf : ClassicalSolution ε T F) (ht : t ∈ Ioo 0 T) (x v : Vel) :
    deriv (fun s => F s x v) t + ε⁻¹ * ⟪v, gradient (fun y => F t y v) x⟫ =
      (ε^2)⁻¹ * Q (F t x) (F t x) v := by
  rw [(hf.hasDerivAt_time ht x v).deriv, sub_add_cancel]

/-- Equation (1.1) at time zero with the right partial time derivative. -/
theorem pde_zero (hf : ClassicalSolution ε T F) (hT : 0 < T) (x v : Vel) :
    derivWithin (fun s => F s x v) (Ici 0) 0 + ε⁻¹ * ⟪v, gradient (fun y => F 0 y v) x⟫ =
      (ε^2)⁻¹ * Q (F 0 x) (F 0 x) v := by
  rw [(hf.hasDerivWithinAt_zero hT x v).derivWithin (uniqueDiffWithinAt_Ici _), sub_add_cancel]

end BoltzmannBlowup.Fluid.ClassicalSolution
