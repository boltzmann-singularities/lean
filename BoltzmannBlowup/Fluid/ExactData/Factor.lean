module

public import BoltzmannBlowup.Fluid.Thermal.Basic
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Dividing a local Maxwellian by the square root of equilibrium

For §2 (`sec:regular`, `eq:approx`) the temperature and density
perturbations have opposite signs. Completing the square expresses
the quotient by √M as a translated and dilated copy of √M with a
smooth scalar amplitude.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

variable {q τ : ℝ}

/-- Gaussian argument after dividing by the temperature scale. -/
theorem scaled_norm (hτ : 0 < τ) (v : Vel) :
    ‖(Real.sqrt τ)⁻¹ • v‖^2 = ‖v‖^2 / τ := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hτ.le,
    div_eq_mul_inv,mul_comm]

/-- Write the exact Maxwellian with the temperature visible in its exponent. -/
theorem maxwell_exp (n : ℝ) (w : Vel) (hτ : 0 < τ) (v : Vel) :
    maxwell n w τ v = n * τ ^ (-(3:ℝ)/2) *
      ((2*Real.pi)^(-(3:ℝ)/2) * Real.exp (-(‖v-w‖^2) / (2*τ))) := by
  rw [maxwell,M,scaled_norm hτ]
  congr 3
  ring

/-- At the reference parameters the physical density is exactly M. -/
theorem equilibrium (v : Vel) : maxwell 1 0 1 v = M v := by
  simp [maxwell]

/-- Relative physical density expressed in the Gaussian weight √M. -/
theorem quotient_exp (n : ℝ) (w : Vel) (hτ : 0 < τ) (v : Vel) :
    maxwell n w τ v / sqrtM v =
      n * τ ^ (-(3:ℝ)/2) * sqrtM v *
        Real.exp (‖v‖^2 / 2 - ‖v-w‖^2 / (2*τ)) := by
  rw [div_eq_iff (sqrtM_pos _).ne',maxwell_exp _ _ hτ]
  have he : ∀ a b c : ℝ, a*b*c*b = a*(b^2*c) := by intros; ring
  rw [he,sqrtM_sq,M,mul_assoc _ (Real.exp _),← Real.exp_add]
  congr 3
  ring

/-- Ratio of square roots at two velocities, with no division. -/
theorem sqrtM_shift (v w : Vel) :
    sqrtM w = sqrtM v * Real.exp (‖v‖^2 / 4 - ‖w‖^2 / 4) := by
  have hc : 0 < (2*Real.pi)^(-(3:ℝ)/2) := by positivity
  simp only [sqrtM,M,Real.sqrt_mul hc.le,← Real.exp_half]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- Scale of the Gaussian left after dividing by √M. -/
def dilation (q : ℝ) := Real.sqrt ((1-q)/(1+q))

/-- Centre of the resulting Gaussian. -/
def centre (q : ℝ) (w : Vel) := (2/(1-q)) • w

/-- Scalar multiplying the translated and rescaled √M. -/
def height (q : ℝ) (w : Vel) :=
  (1-q) * (1+q)^(-(3:ℝ)/2) * Real.exp (‖w‖^2 / (2*(1-q)))

/-- The temperature and density stay in a common positive compact interval. -/
theorem thermal_range (hq : |q| ≤ 1/2) :
    1/2 ≤ 1+q ∧ 1+q ≤ 3/2 ∧ 1/2 ≤ 1-q ∧ 1-q ≤ 3/2 := by
  rw [abs_le] at hq
  exact ⟨by linarith only [hq.1],by linarith only [hq.2],
    by linarith only [hq.2],by linarith only [hq.1]⟩

/-- Dilation in the completed square stays uniformly away from zero. -/
theorem dilation_lower (hq : |q| ≤ 1/2) : 1/2 ≤ dilation q := by
  obtain ⟨h₁,h₂,h₃,_⟩ := thermal_range hq
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (by linarith only [h₁] : 0 < 1+q)).mpr ?_)
  linarith only [h₂,h₃]

private theorem square_identity (hq : |q| ≤ 1/2) (w v : Vel) :
    ‖w‖^2 / (2*(1-q)) +
        (‖v‖^2 / 4 - ‖dilation q • (v-centre q w)‖^2 / 4) =
      ‖v‖^2 / 2 - ‖v-w‖^2 / (2*(1+q)) := by
  obtain ⟨h₁,_,h₂,_⟩ := thermal_range hq
  have hp : 0 < 1+q := by linarith only [h₁]
  have hm : 0 < 1-q := by linarith only [h₂]
  rw [dilation,centre,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (div_nonneg hm.le hp.le),norm_sub_sq_real,norm_sub_sq_real,
    norm_smul,real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

/-- Exact Gaussian factorisation in the fluctuation norm. -/
theorem quotient (hq : |q| ≤ 1/2) (w v : Vel) :
    maxwell (1-q) w (1+q) v / sqrtM v =
      height q w * sqrtM (dilation q • (v-centre q w)) := by
  have hp : 0 < 1+q := by linarith only [(thermal_range hq).1]
  rw [quotient_exp _ _ hp,height,sqrtM_shift v (dilation q • (v-centre q w)),
    ← square_identity hq,Real.exp_add]
  ring


end BoltzmannBlowup.Fluid.Thermal.ExactData
