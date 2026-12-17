module

public import Landau.Conservation.Convolution
public import Landau.Conservation.Translation

/-!
# The divergence form flux of the physical equation

Section 1.1, (1.1) (`eq:Landau`). The velocity flux is the original
antisymmetric Landau integral. It is absolutely convergent, and its
coordinate derivatives can be evaluated using the convolution formula
in relative velocity. These statements involve the singular kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau

open Conservation

/-- The integrand in the classical Landau flux. -/
def velocityFluxIntegrand (h : Vel → ℝ) (i : Fin 3) (v w : Vel) : ℝ :=
  ∑ j, K (v - w) i j * (h w * first h j v - h v * first h j w)

/-- The i-th component of the Landau flux in divergence form. -/
def velocityFlux (h : Vel → ℝ) (i : Fin 3) (v : Vel) : ℝ :=
  ∫ w, velocityFluxIntegrand h i v w

/-- The divergence computed with genuine coordinate line derivatives. -/
def collisionDivergence (h : Vel → ℝ) (v : Vel) : ℝ :=
  ∑ i, lineDeriv ℝ (velocityFlux h i) v (basisVec i)

namespace Conservation

/-- One term of the flux in convolution notation. -/
def fluxEntry (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  collisionMatrix h v i j * first h j v - h v * collisionMatrix (first h j) v i j

/-- The i-th coordinate derivative of the term with indices i and j. -/
def fluxEntryDerivative (h : Vel → ℝ) (i j : Fin 3) (v : Vel) : ℝ :=
  collisionMatrix (first h i) v i j * first h j v + collisionMatrix h v i j * second h i j v -
    (first h i v * collisionMatrix (first h j) v i j + h v * collisionMatrix (second h i j) v i j)

namespace Slice

variable {h : Vel → ℝ} (hh : Slice h)
include hh

private theorem integrable_fluxEntry (i j : Fin 3) (v : Vel) :
    Integrable (fun w => K (v - w) i j * (h w * Conservation.first h j v -
      h v * Conservation.first h j w)) := by
  have ha := (hh.value.decays.finiteCollision v i j).mul_const (Conservation.first h j v)
  have hb := ((hh.first j).decays.finiteCollision v i j).const_mul (h v)
  refine (ha.sub hb).congr (.of_forall fun w => ?_)
  dsimp only [Pi.sub_apply]
  ring

/-- Every integral defining the original velocity flux is absolutely
convergent. -/
theorem integrable_velocityFlux (i : Fin 3) (v : Vel) :
    Integrable (velocityFluxIntegrand h i v) :=
  integrable_finsetSum _ fun j _ => hh.integrable_fluxEntry i j v

/-- Evaluating the two convolutions of a single coordinate contribution. -/
theorem velocityFlux_eq (i : Fin 3) : velocityFlux h i = fun v => ∑ j, fluxEntry h i j v := by
  funext v
  unfold velocityFlux velocityFluxIntegrand
  rw [integral_finsetSum _ (fun j _ => hh.integrable_fluxEntry i j v)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha := (hh.value.decays.finiteCollision v i j).mul_const (Conservation.first h j v)
  have hb := ((hh.first j).decays.finiteCollision v i j).const_mul (h v)
  simp only [fluxEntry, collisionMatrix, Matrix.of_apply]
  rw [← integral_mul_const, ← integral_const_mul, ← integral_sub ha hb]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  ring

/-- The flux has the partial derivatives used to take its divergence. -/
theorem velocityFlux_partial (i : Fin 3) (v : Vel) :
    HasPartial i v (velocityFlux h i) (∑ j, fluxEntryDerivative h i j v) := by
  rw [hh.velocityFlux_eq]
  refine HasPartial.sum (F := fun j => fluxEntry h i j) fun j => ?_
  exact ((hh.field.hasPartial_matrix v i i j).mul (hasPartial_second hh.smooth i j v)).sub
    ((hasPartial_first hh.smooth i v).mul ((hh.field_first j).hasPartial_matrix v i i j))

/-- Entrywise expression for the divergence of the velocity flux. -/
theorem collisionDivergence_eq_sum (v : Vel) :
    collisionDivergence h v = ∑ i, ∑ j, fluxEntryDerivative h i j v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact HasLineDerivAt.lineDeriv (hh.velocityFlux_partial i v)

end Slice
end Conservation
end Landau
