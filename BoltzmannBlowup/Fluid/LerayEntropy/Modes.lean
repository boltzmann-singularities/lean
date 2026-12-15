module

public import BoltzmannBlowup.Fluid.LerayEntropy.Basic
public import BoltzmannBlowup.Fluid.Spectral.Basic
public import BoltzmannBlowup.Fluid.Expansion.Eigenvalues

/-!
# Momentum and the traceless stress

For the limiting energy in Remark 4, `sec:conclude`, the energy
of each velocity slice controls its momentum, and the dissipation
controls the pairing of the collision rate against the jumps of the
traceless stress modes. The Maxwellian square root is included in
these unweighted velocity functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy Expansion

/-- Components of the physical velocity obtained from a square-root fluctuation. -/
def momentum (f : Vel → ℝ) (i : Fin 3) := ∫ v : Vel, 2 * sqrtM v * f v * v i

/-- The traceless stress polynomial multiplied by the square root Maxwellian. -/
def stressMode (i j : Fin 3) := weighted (stress (axis i) (axis j))

/-- The thermal flux polynomial with the same weight. -/
def heatMode (i : Fin 3) := weighted (heat (axis i))

/-- The limiting collision rate paired against one stress jump. -/
def flux (r : Pair → ℝ) (i j : Fin 3) :=
  ∫ p, r p * Spectral.jump (stressMode i j) p ∂collisionVolume

/-- The momentum modes are square integrable. -/
theorem momentum_mem (i : Fin 3) : MemLp (fun v : Vel => 2 * sqrtM v * v i) 2 volume := by
  simp only [mul_assoc]
  exact (memLp_sqrtM_mul (temperate_coord i)).const_mul 2

/-- The stress modes are square integrable. -/
theorem stress_mem (i j : Fin 3) : MemLp (stressMode i j) 2 volume :=
  memLp_sqrtM_mul (temperate_stress _ _)

/-- The heat modes are square integrable. -/
theorem heat_mem (i : Fin 3) : MemLp (heatMode i) 2 volume :=
  memLp_sqrtM_mul (Expansion.temperate_heat _)

/-- The stress modes are continuous. -/
theorem stress_continuous (i j : Fin 3) : Continuous (stressMode i j) :=
  continuous_sqrtM.mul (temperate_stress _ _).1.continuous

/-- The heat modes are continuous. -/
theorem heat_continuous (i : Fin 3) : Continuous (heatMode i) :=
  continuous_sqrtM.mul (Expansion.temperate_heat _).1.continuous

/-- The coordinate formula of the stress. -/
theorem stress_value (i j : Fin 3) (v : Vel) :
    stressMode i j v =
      sqrtM v * (v i * v j - (if i = j then 1 else 0) * ‖v‖^2 / 3) := by
  simp only [stressMode,weighted,stress,inner_axis]
  simp [axis,eq_comm]

/-- Symmetry of the stress. -/
theorem stress_symm (i j : Fin 3) : stressMode i j = stressMode j i := by
  funext v
  rw [stress_value,stress_value,mul_comm (v i)]
  simp only [eq_comm]

/-- The sum of diagonal stress modes vanishes pointwise. -/
theorem stress_trace (v : Vel) : ∑ i, stressMode i i v = 0 := by
  simp only [stress_value,ite_true,one_mul,← sq,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← EuclideanSpace.real_norm_sq_eq]
  simp
  right
  ring

end BoltzmannBlowup.Fluid.LerayEntropy
