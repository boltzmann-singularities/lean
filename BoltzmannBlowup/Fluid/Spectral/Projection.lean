module

public import BoltzmannBlowup.Fluid.Spectral.Orthogonality

/-!
# Orthogonal projection onto the five macroscopic modes

For Remark 4 after `sec:conclude`, the microscopic part is orthogonal
to all five Maxwellian modes. The projection is a contraction and the
pointwise bound gives one common velocity profile for its image.
The main declarations are `P_orthogonal`, `P_contraction`, `P_pointwise` and
`jump_P`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

variable {f g : Vel → ℝ}

/-- Evaluation of a projected function against any velocity L² test. -/
theorem integral_P_mul (f : Vel → ℝ) (hg : MemLp g 2 volume) :
    (∫ v, P f v * g v) =
      ∑ i : Fin 5, (∫ v, basis i v * f v) * ∫ v, basis i v * g v := by
  simp only [P, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (f := fun (i : Fin 5) v =>
    (∫ w, basis i w * f w) * (basis i v * g v))
    (fun i _ => ((basis_memLp i).integrable_mul hg).const_mul _)]
  simp_rw [integral_const_mul]

/-- Projection preserves the five coefficients. -/
theorem basis_mul_P (f : Vel → ℝ) (i : Fin 5) :
    (∫ v, basis i v * P f v) = ∫ v, basis i v * f v := by
  simp_rw [mul_comm (basis i _) (P f _), integral_P_mul f (basis_memLp i), basis_orthonormal]
  simp

/-- Orthogonality of the microscopic part to every macroscopic mode. -/
theorem P_orthogonal (hf : MemLp f 2 volume) (i : Fin 5) :
    (∫ v, basis i v * (f v - P f v)) = 0 := by
  simp only [mul_sub]
  have h₁ : Integrable (fun v => basis i v * f v) := (basis_memLp i).integrable_mul hf
  have h₂ : Integrable (fun v => basis i v * P f v) := (basis_memLp i).integrable_mul (P_memLp f)
  rw [integral_sub h₁ h₂, basis_mul_P, sub_self]

/-- The projected squared norm is exactly the sum of squared coefficients. -/
theorem P_energy (f : Vel → ℝ) :
    (∫ v, P f v ^ 2) = ∑ i : Fin 5, (∫ v, basis i v * f v) ^ 2 := by
  simp_rw [sq, integral_P_mul f (P_memLp f), basis_mul_P]

/-- Pythagorean identity on the representative functions. -/
theorem P_pythagoras (hf : MemLp f 2 volume) :
    (∫ v, (f v - P f v) ^ 2) + (∫ v, P f v ^ 2) = ∫ v, f v ^ 2 := by
  have h := P_memLp f
  have he (v : Vel) : (f v - P f v) ^ 2 =
      f v ^ 2 + P f v ^ 2 - 2 * (P f v * f v) := by ring
  have hi : Integrable (fun v => f v ^ 2 + P f v ^ 2) :=
    hf.integrable_sq.add h.integrable_sq
  have hj : (∫ v, P f v * f v) = ∫ v, P f v ^ 2 := by
    rw [integral_P_mul _ hf,P_energy]
    simp only [sq]
  simp_rw [he]
  have h₀ : Integrable (fun v => P f v * f v) := h.integrable_mul hf
  rw [integral_sub hi (h₀.const_mul 2),
    integral_add hf.integrable_sq h.integrable_sq, integral_const_mul, hj]
  ring

/-- Contraction of the orthogonal projection. -/
theorem P_contraction (hf : MemLp f 2 volume) :
    (∫ v, P f v ^ 2) ≤ (∫ v, f v ^ 2) :=
  (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans_eq (P_pythagoras hf)

/-- Pointwise domination by a fixed integrable velocity profile. -/
theorem P_pointwise (hf : MemLp f 2 volume) (v : Vel) :
    P f v ^ 2 ≤ (∫ w, f w ^ 2) * ∑ i, basis i v ^ 2 := by
  have hp := P_contraction hf
  rw [P_energy] at hp
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 5 => ∫ w, basis i w * f w) (fun i => basis i v)).trans ?_
  exact mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Projection fixes each finite linear combination of the five modes. -/
theorem P_fixed (c : Fin 5 → ℝ) :
    P (fun v => ∑ i, c i * basis i v) = fun v => ∑ i, c i * basis i v := by
  have he (j : Fin 5) : (∫ v, basis j v * ∑ i, c i * basis i v) = c j := by
    simp_rw [Finset.mul_sum, mul_left_comm (basis j _) (c _)]
    rw [integral_finsetSum _ (f := fun i v => c i * (basis j v * basis i v))
      (fun i _ => ((basis_memLp j).integrable_mul (basis_memLp i)).const_mul _)]
    simp_rw [integral_const_mul, basis_orthonormal]
    simp
  ext v
  simp only [P,he]

/-- The projected function has identically vanishing linear collision difference. -/
theorem jump_P (f : Vel → ℝ) (p : Vel × CollisionSpace) : jump (P f) p = 0 := by
  let c (i : Fin 5) := ∫ v, basis i v * f v
  have h (q : Vel × Vel) : sum (P f) q = ∑ i, c i * sum (basis i) q := by
    simp only [sum, P, c, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [jump, h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_sub,show sum (basis i) (Energy.afterPair p) -
    sum (basis i) (Energy.beforePair p) = 0 from jump_basis i p,mul_zero]

end BoltzmannBlowup.Fluid.Spectral
