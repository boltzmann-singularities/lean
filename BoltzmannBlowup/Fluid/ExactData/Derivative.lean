module

public import BoltzmannBlowup.Fluid.ExactData.Factor

/-!
# First variation of the exact initial Maxwellian

The density, temperature and mean of the Maxwellian all vary with
the expansion parameter of §2 (`sec:regular`, `eq:approx`). The
derivative of its fluctuation at zero is the hydrodynamic mode with
the temperature coefficient (|v|² − 5)/2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

/-- The physical density increment divided by √M, before division by the
positive Knudsen number. -/
def variation (u : Vel → Vel) (ψ : Vel → ℝ) (s a : ℝ) (x v : Vel) :=
  (initial s u ψ a x v - M v) / sqrtM v

/-- The equilibrium value of this increment vanishes identically. -/
@[simp] theorem variation_zero (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) :
    variation u ψ 0 a x v = 0 := by
  simp [variation,initial,equilibrium]

/-- The datum is the divided increment. -/
theorem datum_eq (u : Vel → Vel) (ψ : Vel → ℝ) (s a : ℝ) (x v : Vel) :
    datum s u ψ a x v = s⁻¹ * variation u ψ s a x v := by
  rw [datum,variation,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Reconstruction of the physical initial density at every positive
Knudsen number. -/
theorem reconstruct {ε : ℝ} (hε : 0 < ε) (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) :
    M v + ε * sqrtM v * datum ε u ψ a x v = initial ε u ψ a x v := by
  rw [datum,mul_div_cancel₀ _ (mul_pos hε (sqrtM_pos v)).ne',add_sub_cancel]

private theorem exponent (u v : Vel) (d : ℝ) :
    HasDerivAt (fun s : ℝ => ‖v‖^2 / 2 - ‖v-s • u‖^2 / (2*(1+s*d)))
      (⟪v,u⟫ + ‖v‖^2*d/2) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add 1
  have hn := ((hasDerivAt_id' (0:ℝ)).smul_const u).const_sub v
  have hh := (hn.norm_sq.fun_div (hd.const_mul 2) (by norm_num)).const_sub (‖v‖^2/2)
  convert hh using 1
  simp only [zero_smul,sub_zero,one_smul,inner_neg_right,zero_mul,add_zero,mul_one,one_mul]
  ring

private theorem curve (u v : Vel) (d : ℝ) :
    HasDerivAt (fun s : ℝ => (1-s*d) * (1+s*d)^(-(3:ℝ)/2) * sqrtM v *
        Real.exp (‖v‖^2 / 2 - ‖v-s • u‖^2 / (2*(1+s*d))) - sqrtM v)
      (sqrtM v * Expansion.lead u d v) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const d
  have hw := (hd.const_add 1).rpow_const (p := -(3:ℝ)/2) (Or.inl (by norm_num))
  have hh := ((((hd.const_sub 1).fun_mul hw).mul_const (sqrtM v)).fun_mul
    (exponent u v d).exp).sub_const (sqrtM v)
  convert hh using 1
  simp only [Expansion.lead,Expansion.C,zero_smul,sub_zero,zero_mul,add_zero,one_mul,
    Real.one_rpow,mul_one,sub_self,Real.exp_zero]
  ring

/-- The exact density increment is differentiable in the expansion
parameter at the origin with the required first coefficient. -/
theorem variation_deriv (u : Vel → Vel) (ψ : Vel → ℝ) (a : ℝ) (x v : Vel) :
    HasDerivAt (fun s => variation u ψ s a x v)
      (sqrtM v * Expansion.lead (u x) (a * ψ x) v) 0 := by
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), 0 < 1 + s*(a*ψ x) :=
    (show Continuous (fun s : ℝ => 1+s*(a*ψ x)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by norm_num : (0:ℝ) < 1+0*(a*ψ x)))
  refine (curve (u x) v (a*ψ x)).congr_of_eventuallyEq ?_
  filter_upwards [ht] with s hs
  rw [variation,initial,sub_div,quotient_exp _ _ hs,
    ← sqrtM_sq v,sq (sqrtM v),mul_div_cancel_right₀ _ (sqrtM_pos _).ne']


end BoltzmannBlowup.Fluid.Thermal.ExactData
