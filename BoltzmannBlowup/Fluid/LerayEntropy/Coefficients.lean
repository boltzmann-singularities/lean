module

public import BoltzmannBlowup.Fluid.LerayEntropy.Dual

/-!
# Viscosity and thermal conductivity

The Legendre formulas use the stress tensor with all nine components
and the heat vector with three components. For the isotropic kernel in
Remark 4, `sec:conclude`, they give viscosity two and thermal conductivity
three.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

/-- The jump is homogeneous with respect to scalar multiplication. -/
theorem jump_scale (c : ℝ) (f : Vel → ℝ) (p : Pair) :
    Spectral.jump (fun v => c * f v) p = c * Spectral.jump f p := by
  simp only [Spectral.jump,Spectral.sum]
  ring

/-- Inverting the linearised collision operator on the stress doubles every component. -/
theorem stress_inverse (i j : Fin 3) :
    InverseMode (fun v => 2 * stressMode i j v) (stressMode i j) := by
  refine ⟨(stress_mem i j).const_mul 2, fun t ht => ?_⟩
  simp_rw [jump_scale,mul_left_comm (Spectral.jump t _) (2:ℝ)]
  rw [integral_const_mul,stress_pair ht]
  ring

/-- The inverse multiplies the thermal modes by three. -/
theorem heat_inverse (i : Fin 3) :
    InverseMode (fun v => 3 * heatMode i v) (heatMode i) := by
  refine ⟨(heat_mem i).const_mul 3, fun t ht => ?_⟩
  simp_rw [jump_scale,mul_left_comm (Spectral.jump t _) (3:ℝ)]
  rw [integral_const_mul,heat_pair ht]
  ring

/-- Viscosity defined by the Legendre transform of the Dirichlet form. -/
def viscosity := (1/5:ℝ) *
  dualDirichlet (fun z : Fin 3 × Fin 3 => stressMode z.1 z.2)

/-- Thermal conductivity defined by the Legendre transform. -/
def conductivity := (4/15:ℝ) * dualDirichlet heatMode

/-- Exact viscosity of the isotropic collision operator. -/
theorem viscosity_eq : viscosity = 2 := by
  unfold viscosity
  have h₀ := dual_eq (ι := Fin 3 × Fin 3)
    (ψ := fun z => stressMode z.1 z.2)
    (σ := fun z v => 2 * stressMode z.1 z.2 v)
    (by rintro ⟨i,j⟩; exact stress_inverse i j)
  rw [h₀,Fintype.sum_prod_type]
  simp_rw [mul_assoc, integral_const_mul, stress_gram]
  have h (i j : Fin 3) : covariance i j i j = 1 + (1/3:ℝ) * delta i j := by
    by_cases hij : i = j
    · subst j
      norm_num [covariance,delta]
    · norm_num [covariance,delta,hij,Ne.symm hij]
  simp_rw [h]
  norm_num [delta,mul_ite,Finset.sum_add_distrib,mul_add]

/-- Exact thermal conductivity of the isotropic collision operator. -/
theorem conductivity_eq : conductivity = 3 := by
  unfold conductivity
  rw [dual_eq heat_inverse]
  simp_rw [mul_assoc, integral_const_mul, heat_gram]
  norm_num [delta]

end BoltzmannBlowup.Fluid.LerayEntropy
