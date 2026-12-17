module

public import Landau.Kernel.Cost
public import Landau.Kernel.Shell

/-!
# The two Coulomb estimates of §2

`kernel_estimate` proves both inequalities of `eq:kernel` with the same
explicit numerical constant, uniformly on 0 < s ≤ 1. The singular
integrals in these inequalities are absolutely convergent by
`coulomb_integrable` and `coulomb_weight_integrable`. The high-velocity
estimates use continuous radial majorants in place of dyadic sums.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace Landau

/-- Continuity of the spatial logarithmic derivative weight. -/
theorem continuous_zeta : Continuous (fun z : Phase => zeta z.1 z.2) := by
  have h := continuous_bracket.comp (continuous_snd (X := Vel))
  have hD := D_continuousOn.comp_continuous h (fun z => (bracket_pos z.2).le)
  exact hD.div (continuous_bracket.comp (hD.smul continuous_fst)) (fun _ => (bracket_pos _).ne')

/-- The local derivative cost is continuous in both phase variables at fixed s. -/
theorem continuous_lam (s : ℝ) : Continuous (fun z : Phase => lam s z.1 z.2) :=
  continuous_const.add (continuous_const.mul continuous_zeta)

/-- Elementary two-derivative estimate before applying the kernel bound. -/
theorem lam_sq_le {s : ℝ} (hs : 0 ≤ s) (y v : Vel) :
    lam s y v ^ 2 ≤ 2 + 2 * s ^ 2 * D (bracket v) ^ 2 := by
  have hl := zero_le_one.trans (one_le_lam hs y v)
  have h : lam s y v ≤ 1 + s * D (bracket v) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (zeta_le_D y v) hs)
  exact (pow_le_pow_left₀ hl h 2).trans (by nlinarith [sq_nonneg (s * D (bracket v) - 1)])

namespace Kernel

/-- A positive integrable majorant for the derivative cost on the incoming partner. -/
theorem partner_bound {s : ℝ} (hs : 0 < s) (y v : Vel) :
    Bound (fun u => coulomb s y v u * lam s (y - s • u) (v - u) ^ 2)
      (2 * potential s y v + 2 * s ^ 2 * (32 * π * Hstar 2 s)) := by
  have h₀ : Bound (coulomb s y v) (potential s y v) :=
    ⟨coulomb_nonneg _ _ _, coulomb_integrable hs y v, le_rfl⟩
  have h₁ := h₀.mul (by norm_num : (0 : ℝ) ≤ 2)
  have h₂ := (weighted_bound hs y v (by decide : (2 : ℕ) ∈ Icc 1 3)).mul
    (by positivity : 0 ≤ 2 * s ^ 2)
  have hc := (continuous_lam s).comp
    (show Continuous (fun u : Vel => (y - s • u, v - u)) by fun_prop)
  simp only [Function.comp_def] at hc
  refine (h₁.add h₂).mono (fun u => mul_nonneg (coulomb_nonneg _ _ _ _) (sq_nonneg _))
    ((coulomb_measurable s y v).mul (hc.pow 2).measurable).aestronglyMeasurable ?_
  exact .of_forall fun u =>
    (mul_le_mul_of_nonneg_left (lam_sq_le hs.le (y - s • u) (v - u))
      (coulomb_nonneg s y v u)).trans_eq (by ring)

/-- The additional cost of differentiating the incoming profile is bounded. -/
theorem partner_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    (∫ u, coulomb s y v u * lam s (y - s • u) (v - u) ^ 2) ≤
      2 * potential s y v + 64 * π := by
  refine (partner_bound hs.1 y v).le.trans (add_le_add le_rfl ?_)
  linarith [mul_le_mul_of_nonneg_left (sq_mul_Hstar_two_le hs) Real.pi_pos.le]

/-- A uniform half power of velocity times the undifferentiated potential. -/
theorem potential_sqrt_gain {s : ℝ} (hs : 0 < s) (y v : Vel) :
    potential s y v ≤ 80 * π * (√(bracket v))⁻¹ * (√s)⁻¹ := by
  have hR := bracket_pos v
  have h : √(bracket v) ≤ bracket v :=
    (Real.sqrt_le_left hR.le).mpr (by nlinarith [one_le_bracket v])
  have hi := (mul_le_mul_of_nonneg_right h (potential_nonneg s y v)).trans
    ((potential_mul_bracket_le hs y v).trans
      (mul_le_mul_of_nonneg_left (M_le_inv_sqrt hs) (by positivity)))
  exact ((le_inv_mul_iff₀ (Real.sqrt_pos.mpr hR)).mpr hi).trans_eq (by ring)

end Kernel

/-- Absolute convergence of the incoming local derivative integral in `eq:kernel`. -/
theorem coulomb_weight_integrable {s : ℝ} (hs : 0 < s) (y v : Vel) :
    Integrable (fun u => coulomb s y v u * lam s (y - s • u) (v - u) ^ 2) :=
  (Kernel.partner_bound hs y v).integrable

/-- A common numerical constant for the two inequalities of `eq:kernel`. -/
def kernelConstant : ℝ := 12 * Kernel.logConstant + 2 * Kernel.costConstant + 384 * π

/-- Positivity of the numerical kernel constant. -/
theorem kernelConstant_pos : 0 < kernelConstant := by
  have := Kernel.logConstant_pos
  have := Kernel.costConstant_pos
  unfold kernelConstant
  positivity

/-- The first inequality of `eq:kernel`, including the partner term. -/
theorem kernel_quarter_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    lam s y v ^ 2 * potential s y v +
      (∫ u, coulomb s y v u * lam s (y - s • u) (v - u) ^ 2) ≤
    kernelConstant * Lambda s ^ (1 / 4 : ℝ) := by
  have hL := Real.one_le_rpow (Kernel.one_le_Lambda hs) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hC := Kernel.costConstant_pos
  have hR := Real.one_le_sqrt.mpr (one_le_bracket v)
  have hc := (div_le_self (by positivity : 0 ≤ 2 * Kernel.costConstant) hR).trans
    (le_mul_of_one_le_right (by positivity) hL)
  have hp := le_mul_of_one_le_right Real.pi_pos.le hL
  unfold kernelConstant
  linarith [Kernel.local_weighted hs y v, Kernel.partner_le hs y v,
    potential_le_quarter hs y v, Real.pi_pos]

/-- The velocity gain in the second inequality of `eq:kernel`. -/
theorem kernel_velocity_le {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (y v : Vel) :
    lam s y v ^ 2 * potential s y v ≤
      kernelConstant * bracket v ^ (-(1 / 2 : ℝ)) * (1 + s ^ (-(1 / 2 : ℝ))) := by
  have hs₀ := hs.1
  have hR := bracket_pos v
  have hL := Kernel.logConstant_pos
  have hC := Kernel.costConstant_pos
  have hp₁ : 320 * π ≤ kernelConstant := by unfold kernelConstant; linarith [Real.pi_pos]
  have hp₂ : 2 * Kernel.costConstant ≤ kernelConstant := by
    unfold kernelConstant
    linarith [Real.pi_pos]
  rw [Real.rpow_neg hR.le, Real.rpow_neg hs₀.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  refine (Kernel.local_weighted hs y v).trans ?_
  calc
    _ ≤ 4 * (80 * π * (√(bracket v))⁻¹ * (√s)⁻¹) +
        2 * Kernel.costConstant / √(bracket v) :=
      add_le_add (mul_le_mul_of_nonneg_left (Kernel.potential_sqrt_gain hs₀ y v) (by norm_num))
        le_rfl
    _ = (320 * π) * ((√(bracket v))⁻¹ * (√s)⁻¹) +
        2 * Kernel.costConstant * (√(bracket v))⁻¹ := by ring
    _ ≤ kernelConstant * ((√(bracket v))⁻¹ * (√s)⁻¹) +
        kernelConstant * (√(bracket v))⁻¹ := add_le_add
      (mul_le_mul_of_nonneg_right hp₁ (by positivity))
      (mul_le_mul_of_nonneg_right hp₂ (by positivity))
    _ = _ := by ring

/-- Both Coulomb estimates of §2 (`eq:kernel`) hold with a single constant. -/
theorem kernel_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y v,
      lam s y v ^ 2 * potential s y v +
        (∫ u, coulomb s y v u * lam s (y - s • u) (v - u) ^ 2) ≤
          C * Lambda s ^ (1 / 4 : ℝ) ∧
      lam s y v ^ 2 * potential s y v ≤
        C * bracket v ^ (-(1 / 2 : ℝ)) * (1 + s ^ (-(1 / 2 : ℝ))) :=
  ⟨kernelConstant, kernelConstant_pos,
    fun _ hs y v => ⟨kernel_quarter_le hs y v, kernel_velocity_le hs y v⟩⟩

end Landau
