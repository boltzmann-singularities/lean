module

public import BoltzmannBlowup.Fluid.Expansion.Moments
public import BoltzmannBlowup.Fluid.Energy.Collision

/-!
# The five velocity modes and the linear collision difference

For Remark 4 after `sec:conclude`, the velocity functions are
unweighted L² representatives. Thus the square root of the Maxwellian
is included both in the modes and at the partner variable in the
linearised collision difference.
The main declarations are `basis`, `P`, `jump`, `dirichlet` and `jump_memLp`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Expansion
open Energy (beforePair afterPair collisionVolume before_preserving after_preserving)

/-- Density, the three momenta and the centred energy, in that order. -/
def basis (i : Fin 5) (v : Vel) : ℝ :=
  ![sqrtM v, v 0 * sqrtM v, v 1 * sqrtM v, v 2 * sqrtM v,
    ((‖v‖ ^ 2 - 3) / Real.sqrt 6) * sqrtM v] i

/-- Projection onto the five collision invariants. -/
def P (f : Vel → ℝ) (v : Vel) : ℝ :=
  ∑ i : Fin 5, (∫ w, basis i w * f w) * basis i v

/-- Each basis function is continuous on the whole velocity space. -/
theorem basis_continuous (i : Fin 5) : Continuous (basis i) := by
  have h (j : Fin 3) : Continuous (fun v : Vel => v j * sqrtM v) :=
    (show Continuous (fun v : Vel => v j) by fun_prop).mul continuous_sqrtM
  fin_cases i
  · exact continuous_sqrtM
  · exact h 0
  · exact h 1
  · exact h 2
  · exact (show Continuous (fun v : Vel => (‖v‖ ^ 2 - 3) / Real.sqrt 6)
      by fun_prop).mul continuous_sqrtM

/-- The centred energy polynomial has temperate growth. -/
theorem temperate_heat :
    Function.HasTemperateGrowth (fun v : Vel => (‖v‖ ^ 2 - 3) / Real.sqrt 6) := by
  simp only [div_eq_mul_inv]
  exact ((Function.hasTemperateGrowth_norm_sq Vel).sub
    (Function.HasTemperateGrowth.const _)).mul (Function.HasTemperateGrowth.const _)

/-- Each basis function is square integrable. -/
theorem basis_memLp (i : Fin 5) : MemLp (basis i) 2 volume := by
  have h (j : Fin 3) : MemLp (fun v : Vel => v j * sqrtM v) 2 volume := by
    simpa only [mul_comm (sqrtM _)] using memLp_sqrtM_mul (temperate_coord j)
  fin_cases i
  · exact memLp_sqrtM
  · exact h 0
  · exact h 1
  · exact h 2
  · change MemLp (fun v : Vel => ((‖v‖ ^ 2 - 3) / Real.sqrt 6) * sqrtM v) 2 volume
    simpa only [mul_comm (sqrtM _)] using memLp_sqrtM_mul temperate_heat

/-- The projected representative is continuous. -/
theorem P_continuous (f : Vel → ℝ) : Continuous (P f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (basis_continuous i)

/-- The finite projection always belongs to L². -/
theorem P_memLp (f : Vel → ℝ) : MemLp (P f) 2 volume := by
  let g (i : Fin 5) (v : Vel) := (∫ w, basis i w * f w) * basis i v
  have hg (i : Fin 5) : MemLp (g i) 2 volume := (basis_memLp i).const_mul _
  exact memLp_finsetSum Finset.univ (f := g) (fun i _ => hg i)

/-- Linearised two-particle density. -/
def sum (f : Vel → ℝ) (q : Vel × Vel) : ℝ :=
  f q.1 * sqrtM q.2 + sqrtM q.1 * f q.2

/-- Outgoing minus incoming linearised density. -/
def jump (f : Vel → ℝ) (p : Vel × CollisionSpace) : ℝ :=
  sum f (afterPair p) - sum f (beforePair p)

/-- The full squared norm of the collision difference, without a prefactor. -/
def dirichlet (f : Vel → ℝ) : ℝ := ∫ p, jump f p ^ 2 ∂collisionVolume

variable {f g : Vel → ℝ}

/-- A tensor of two square-integrable velocity functions is square integrable. -/
theorem tensor_memLp (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    MemLp (fun q : Vel × Vel => f q.1 * g q.2) 2 (volume.prod volume) := by
  refine (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd)).mpr ?_
  simp only [Pi.mul_apply,mul_pow]
  exact hf.integrable_sq.mul_prod hg.integrable_sq

/-- Square integrability of the linearised two-particle density. -/
theorem sum_memLp (hf : MemLp f 2 volume) :
    MemLp (sum f) 2 (volume.prod volume) :=
  (tensor_memLp hf memLp_sqrtM).add (tensor_memLp memLp_sqrtM hf)

/-- The linearised jump acts from velocity L² into collision L². -/
theorem jump_memLp (hf : MemLp f 2 volume) : MemLp (jump f) 2 collisionVolume :=
  ((sum_memLp hf).comp_measurePreserving after_preserving).sub
    ((sum_memLp hf).comp_measurePreserving before_preserving)

/-- Nonnegativity of the collision form. -/
theorem dirichlet_nonneg (f : Vel → ℝ) : 0 ≤ dirichlet f :=
  integral_nonneg fun _ => sq_nonneg _

end BoltzmannBlowup.Fluid.Spectral
