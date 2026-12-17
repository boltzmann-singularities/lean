module

public import Landau.Conservation.VelocityFlux
public import Landau.Conservation.Physical

/-!
# Equivalence of the divergence and nondivergence equations

Section 1.1, (1.1) (`eq:Landau`). The two mixed gradient terms cancel
by symmetry of the matrix. The distributional second divergence of K
gives the local reaction. We obtain pointwise equality of the two
operators and equivalence of both formulations of the kinetic equation
for the velocity slices constructed in §3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Landau

/-- Divergence form of the Landau equation, including absolute convergence
of the flux and existence of every derivative entering its divergence. -/
def LandauDivergenceEquation (f : Gas) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v i, Integrable (velocityFluxIntegrand (f t x) i v) ∧
    LineDifferentiableAt ℝ (velocityFlux (f t x) i) v (basisVec i)) ∧
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
    HasDerivWithinAt (fun r => f r (x + r • v) v)
      (collisionDivergence (f t (x + t • v)) v) (Ico 0 1) t

namespace Conservation

private theorem matrix_comm (f : Vel → ℝ) (v : Vel) (i j : Fin 3) :
    collisionMatrix f v i j = collisionMatrix f v j i := by
  rw [collisionMatrix_eq_average]
  simpa using (average_isHermitian (fun u => f (v - u))).apply j i

private theorem gradient_cancel (h : Vel → ℝ) (v : Vel) :
    (∑ i, ∑ j, collisionMatrix (first h i) v i j * first h j v) =
      ∑ i, ∑ j, first h i v * collisionMatrix (first h j) v i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_comm, mul_comm]

namespace Slice

variable {h : Vel → ℝ} (hh : Slice h)
include hh

/-- Contraction of the Coulomb convolution with the Hessian of the
incoming distribution equals the local point source. -/
theorem matrix_second_sum (v : Vel) :
    ∑ i, ∑ j, collisionMatrix (Conservation.second h i j) v i j = -(8 * Real.pi * h v) := by
  rw [← hh.field.div_div_K (ddf := Conservation.second h) hh.field_first v]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [collisionMatrix, Matrix.of_apply]
  exact integral_congr_ae (.of_forall fun w =>
    congrArg (· * Conservation.second h i j w) (K_sub_swap v w i j))

/-- Pointwise equality of the two forms of the original Landau operator. -/
theorem collisionDivergence_eq (v : Vel) : collisionDivergence h v = collision h v := by
  rw [hh.collisionDivergence_eq_sum]
  simp only [fluxEntryDerivative, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, gradient_cancel, hh.matrix_second_sum]
  change _ = diffusionTerm h v + 8 * Real.pi * h v ^ 2
  unfold diffusionTerm
  ring

end Slice
end Conservation

/-- The two kinetic equations are equivalent on smooth, decaying
velocity slices. No space or time derivative bounds enter the conversion. -/
theorem landau_divergence_iff {f : Gas} (hf : ∀ t ∈ Ico (0 : ℝ) 1,
    ∀ x, Conservation.Slice (f t x)) : LandauDivergenceEquation f ↔ LandauEquation f := by
  constructor
  · intro h
    refine ⟨fun t ht x v => (hf t ht x).value.decays.finiteCollision v, ?_⟩
    intro t ht x v
    rw [← (hf t ht _).collisionDivergence_eq]
    exact h.2 t ht x v
  · intro h
    refine ⟨?_, ?_⟩
    · intro t ht x v i
      exact ⟨(hf t ht x).integrable_velocityFlux i v,
        HasLineDerivAt.lineDifferentiableAt ((hf t ht x).velocityFlux_partial i v)⟩
    intro t ht x v
    rw [(hf t ht _).collisionDivergence_eq]
    exact h.2 t ht x v

/-- The solution constructed in §3 also solves the original divergence
form of the Landau equation. -/
theorem Controlled.landau_divergence {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) : LandauDivergenceEquation (physical ε g) :=
  (landau_divergence_iff (fun _ ht => hg.slice ht)).mpr hg.landau

end Landau
