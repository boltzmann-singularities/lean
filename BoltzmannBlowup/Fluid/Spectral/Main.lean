module

public import BoltzmannBlowup.Fluid.Spectral.Compact

/-!
# The Maxwellian L² spectral gap

For Remark 4 after `sec:conclude`, the integrated square of the
linearised collision difference controls the full velocity L² norm
after subtraction of the five Gaussian collision modes. The estimate
uses no velocity cutoff and the constant is independent of the function.
The main declarations are `microscopic_gap` and `gap`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.Spectral

variable {f : Vel → ℝ}

/-- Scaling the test function scales the collision form quadratically. -/
theorem dirichlet_scale (f : Vel → ℝ) (a : ℝ) :
    dirichlet (fun v => a * f v) = a ^ 2 * dirichlet f := by
  have h (p) : jump (fun v => a * f v) p = a * jump f p := by
    unfold jump sum
    ring
  simp only [dirichlet,h,mul_pow,integral_const_mul]

/-- Subtracting the macroscopic projection does not change the form. -/
theorem dirichlet_sub_P (f : Vel → ℝ) : dirichlet (fun v => f v - P f v) = dirichlet f := by
  have h (p) : jump (fun v => f v - P f v) p = jump f p - jump (P f) p := by
    unfold jump sum
    ring
  simp only [dirichlet,h,jump_P,sub_zero]

/-- Coercivity on the entire orthogonal complement of the null space. -/
theorem microscopic_gap :
    ∃ C > (0 : ℝ), ∀ {f : Vel → ℝ}, Measurable f → MemLp f 2 volume →
      Microscopic f → (∫ v, f v ^ 2) ≤ C * dirichlet f := by
  obtain ⟨α,hα,h⟩ := unit_gap
  refine ⟨α⁻¹,by positivity,fun {f} hm hf ho => ?_⟩
  by_cases hp : 0 < ∫ v, f v ^ 2
  · let a := (Real.sqrt (∫ v, f v ^ 2))⁻¹
    have ha : a ^ 2 = (∫ v, f v ^ 2)⁻¹ := by
      unfold a
      rw [inv_pow,Real.sq_sqrt hp.le]
    have hu : (∫ v, (a * f v) ^ 2) = 1 := by
      simp only [mul_pow,integral_const_mul,ha,inv_mul_cancel₀ hp.ne']
    have hz : Microscopic (fun v => a * f v) := by
      intro i
      simp_rw [mul_left_comm (basis i _) a,integral_const_mul,ho i,mul_zero]
    have he := h (hm.const_mul a) (hf.const_mul a) hu hz
    rw [dirichlet_scale,ha,le_inv_mul_iff₀ hp] at he
    rw [le_inv_mul_iff₀ hα,mul_comm]
    exact he
  · exact (le_of_not_gt hp).trans (mul_nonneg (by positivity) (dirichlet_nonneg f))

/-- The whole-space L² spectral gap for the linearised Maxwell collision
operator, in the normalisation of the square-root fluctuation. -/
theorem gap : ∃ C > (0 : ℝ), ∀ {f : Vel → ℝ}, Measurable f → MemLp f 2 volume →
    (∫ v, (f v - P f v) ^ 2) ≤ C * ∫ p, jump f p ^ 2 ∂Energy.collisionVolume := by
  obtain ⟨C,hC,h⟩ := microscopic_gap
  refine ⟨C,hC,fun {f} hm hf => ?_⟩
  have hb := h (f := fun v => f v - P f v) (hm.sub (P_continuous f).measurable)
    (hf.sub (P_memLp f)) (P_orthogonal hf)
  rw [dirichlet_sub_P] at hb
  exact hb

end BoltzmannBlowup.Fluid.Spectral
