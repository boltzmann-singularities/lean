module

public import BoltzmannBlowup.Fluid.Spectral.Basic
public import BoltzmannBlowup.Fluid.LerayEntropy.Gaussian
public import BoltzmannBlowup.Fluid.Regular.Gamma

/-!
# Orthonormal collision invariants

For the Maxwellian limit of Remark 4 after `sec:conclude`, the
centred energy coefficient is normalised using the fourth
Gaussian moment. The five modes lie in the kernel of the linear
collision difference by momentum and energy conservation.
The main declarations are `basis_orthonormal` and `jump_basis`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Spectral

open Expansion
open Energy (beforePair afterPair)

/-- Centered and normalised energy. -/
def thermal (v : Vel) : ℝ := (‖v‖ ^ 2 - 3) / Real.sqrt 6

/-- Polynomial part of each collision invariant. -/
def mode (i : Fin 5) (v : Vel) : ℝ := ![(1 : ℝ),v 0,v 1,v 2,thermal v] i

/-- Removing the Gaussian factor from a mode. -/
theorem basis_eq (i : Fin 5) (v : Vel) : basis i v = mode i v * sqrtM v := by
  fin_cases i <;> simp [basis,mode,thermal]

private theorem thermal_mean : (∫ v, thermal v * M v) = 0 := by
  have he (v : Vel) : thermal v * M v = (‖v‖ ^ 2 * M v - 3 * M v) / Real.sqrt 6 := by
    unfold thermal
    ring
  simp_rw [he]
  rw [integral_div, integral_sub (integrable_norm_pow_mul_M 2) (integrable_M.const_mul 3),
    integral_norm_sq_mul_M,integral_const_mul,integral_M]
  norm_num

private theorem thermal_product :
    (∫ v, thermal v * thermal v * M v) = 1 := by
  have he (v : Vel) : thermal v * thermal v * M v =
      (‖v‖ ^ 4 * M v - 6 * (‖v‖ ^ 2 * M v) + 9 * M v) / 6 := by
    rw [← sq,thermal,div_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hi := integrable_norm_pow_mul_M 4
  have hj := (integrable_norm_pow_mul_M 2).const_mul 6
  simp_rw [he]
  rw [integral_div, integral_add (f := fun v => ‖v‖ ^ 4 * M v - 6 * (‖v‖ ^ 2 * M v))
    (hi.sub hj) (integrable_M.const_mul _), integral_sub hi hj, integral_const_mul,
    integral_const_mul, LerayEntropy.integral_norm_fourth, integral_norm_sq_mul_M,integral_M]
  norm_num

private theorem momentum_mean (i : Fin 3) : (∫ v : Vel, v i * M v) = 0 :=
  integral_odd_mul_M fun _ => rfl

private theorem momentum_thermal (i : Fin 3) : (∫ v : Vel, v i * thermal v * M v) = 0 :=
  integral_odd_mul_M fun v => by simp [thermal]

private theorem thermal_momentum (i : Fin 3) : (∫ v : Vel, thermal v * v i * M v) = 0 :=
  integral_odd_mul_M fun v => by simp [thermal]

private theorem momentum_product (i j : Fin 3) :
    (∫ v : Vel, v i * v j * M v) = if i = j then 1 else 0 := by
  have h := integral_inner_mul_inner_mul_M (axis i) (axis j)
  simp only [inner_axis] at h
  simpa [axis, eq_comm] using h

/-- The five modes are orthonormal for unweighted Lebesgue measure. -/
theorem basis_orthonormal (i j : Fin 5) :
    (∫ v, basis i v * basis j v) = if i = j then 1 else 0 := by
  have he (v : Vel) : basis i v * basis j v = mode i v * mode j v * M v := by
    rw [basis_eq,basis_eq,mul_mul_mul_comm,← sq,sqrtM_sq]
  simp_rw [he]
  fin_cases i <;> fin_cases j <;>
    norm_num [mode,integral_M,thermal_mean,thermal_product,momentum_mean,momentum_thermal,
      thermal_momentum,momentum_product]

/-- Classical collision law for the polynomial modes. -/
theorem mode_collision (i : Fin 5) (p : Vel × CollisionSpace) :
    mode i (afterPair p).1 + mode i (afterPair p).2 =
      mode i p.1 + mode i p.2.1 := by
  have hm (j : Fin 3) : (afterPair p).1 j + (afterPair p).2 j = p.1 j + p.2.1 j :=
    congrArg (fun z : Vel => z j) (collision_momentum p.1 p.2.1 p.2.2.val)
  have he : ‖(afterPair p).1‖ ^ 2 + ‖(afterPair p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2 :=
    collision_energy _ _ _ (norm_eq_of_mem_sphere p.2.2)
  fin_cases i <;> simp [mode,hm]
  unfold thermal
  rw [← add_div, ← add_div]
  congr 1
  linarith only [he]

/-- The five basis vectors are exact null modes. -/
theorem jump_basis (i : Fin 5) (p : Vel × CollisionSpace) : jump (basis i) p = 0 := by
  have he (q : Vel × Vel) :
      sum (basis i) q = (mode i q.1 + mode i q.2) * (sqrtM q.1 * sqrtM q.2) := by
    rw [sum,basis_eq,basis_eq]
    ring
  have hs : sqrtM (afterPair p).1 * sqrtM (afterPair p).2 = sqrtM p.1 * sqrtM p.2.1 :=
    Regular.sqrtM_pair _ _
  rw [jump,he,he,mode_collision,hs]
  exact sub_self _

end BoltzmannBlowup.Fluid.Spectral
