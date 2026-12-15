module

public import BoltzmannBlowup.Fluid.Expansion.Preparation
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Velocity moments of the leading fluctuation

For `eq:approx` in §2 (`sec:regular`) we pass from a velocity L² error to
density and current bounds. Here we compute the reference moments
`integral_lead_mul_M` and `integral_lead_smul`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- Coordinate form of the inner product against the unit vectors. -/
theorem inner_axis (v : Vel) (i : Fin 3) : ⟪v, axis i⟫ = v i := by
  simp [axis, EuclideanSpace.inner_single_right]

/-- The standard axes have unit length. -/
theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

/-- Growth bound for coordinate projections. -/
theorem temperate_coord (i : Fin 3) :
    Function.HasTemperateGrowth (fun v : Vel => v i) := by
  simpa only [inner_axis] using temperate_inner_right (axis i)

/-- Growth bound for the thermal mode. -/
theorem temperate_C : Function.HasTemperateGrowth C := by
  unfold C
  simp only [div_eq_mul_inv]
  exact ((Function.hasTemperateGrowth_norm_sq Vel).sub
    (Function.HasTemperateGrowth.const _)).mul (Function.HasTemperateGrowth.const _)

/-- Growth bound for a general leading mode at fixed macroscopic fields. -/
theorem temperate_lead (u : Vel) (θ : ℝ) : Function.HasTemperateGrowth (lead u θ) :=
  (temperate_inner_right u).add (temperate_C.mul (Function.HasTemperateGrowth.const _))

/-- The Maxwellian is even. -/
theorem M_neg (v : Vel) : M (-v) = M v := by simp only [M, norm_neg]

/-- Odd polynomials have zero Gaussian average. -/
theorem integral_odd_mul_M {f : Vel → ℝ} (hf : ∀ v, f (-v) = -f v) :
    (∫ v, f v * M v) = 0 := by
  simpa only [hf, M_neg, neg_mul, integral_neg, neg_eq_self] using
    integral_neg_eq_self (fun v => f v * M v) volume

/-- The total thermal energy is three times the one-dimensional variance. -/
theorem integral_norm_sq_mul_M : (∫ v : Vel, ‖v‖ ^ 2 * M v) = 3 := by
  have h (i : Fin 3) : (∫ v : Vel, v i ^ 2 * M v) = 1 := by
    simpa only [inner_axis, norm_axis, one_pow] using integral_inner_sq_mul_M (axis i)
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  rw [integral_finsetSum _ (f := fun (i : Fin 3) (v : Vel) => v i ^ 2 * M v)
    (fun i _ => integrable_mul_M ((temperate_coord i).pow 2))]
  simp [h]

/-- The thermal mode has mass minus one. -/
theorem integral_C_mul_M : (∫ v : Vel, C v * M v) = -1 := by
  have h (v : Vel) : C v * M v = (‖v‖ ^ 2 * M v - 5 * M v) * (2 : ℝ)⁻¹ := by
    unfold C
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_sub (integrable_norm_pow_mul_M 2)
    (integrable_M.const_mul 5), integral_norm_sq_mul_M, integral_const_mul, integral_M]
  norm_num

/-- The leading fluctuation prescribes a change of density by `-θ`. -/
theorem integral_lead_mul_M (u : Vel) (θ : ℝ) :
    (∫ v : Vel, lead u θ v * M v) = -θ := by
  have h (v : Vel) : lead u θ v * M v = ⟪v, u⟫ * M v + θ * (C v * M v) := by
    unfold lead
    ring
  simp_rw [h]
  rw [integral_add (integrable_mul_M (temperate_inner_right u))
    ((integrable_mul_M temperate_C).const_mul θ),
    integral_odd_mul_M (fun v => inner_neg_left _ _), integral_const_mul, integral_C_mul_M]
  ring

/-- The square root Maxwellian belongs to velocity L². -/
theorem memLp_sqrtM : MemLp sqrtM 2 volume := by
  rw [memLp_two_iff_integrable_sq continuous_sqrtM.aestronglyMeasurable]
  simpa only [sqrtM_sq] using integrable_M

/-- The square root Maxwellian still belongs to L² with one velocity weight. -/
theorem memLp_norm_mul_sqrtM : MemLp (fun v => ‖v‖ * sqrtM v) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_id.norm.mul continuous_sqrtM).aestronglyMeasurable).mpr ?_
  simpa only [Pi.mul_apply, id_eq, mul_pow, sqrtM_sq] using integrable_norm_pow_mul_M 2

/-- Polynomial multiples of the square root Maxwellian belong to L². -/
theorem memLp_sqrtM_mul {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    MemLp (fun v => sqrtM v * f v) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_sqrtM.mul hf.1.continuous).aestronglyMeasurable).mpr ?_
  simp only [Pi.mul_apply, mul_pow, sqrtM_sq, mul_comm (M _)]
  exact integrable_mul_M (hf.pow 2)

/-- A velocity fluctuation in L² defines an absolutely integrable momentum. -/
theorem integrable_momentum {g : Vel → ℝ} (hg : MemLp g 2 volume) :
    Integrable (fun v => (sqrtM v * g v) • v) := by
  apply (memLp_norm_mul_sqrtM.norm.integrable_mul hg.norm).mono'
  · exact (continuous_sqrtM.aestronglyMeasurable.mul hg.aestronglyMeasurable).smul
      continuous_id.aestronglyMeasurable
  · filter_upwards with v
    simp only [norm_smul, norm_mul, Pi.mul_apply, norm_norm]
    exact le_of_eq (by ring)

/-- The Maxwellian has integrable momentum. -/
theorem integrable_M_smul : Integrable (fun v : Vel => M v • v) := by
  simpa only [← sq, sqrtM_sq] using integrable_momentum memLp_sqrtM

/-- The Maxwellian has zero momentum. -/
theorem integral_M_smul : (∫ v : Vel, M v • v) = 0 := by
  refine ext_inner_left ℝ fun w => ?_
  rw [← integral_inner integrable_M_smul, inner_zero_right]
  simp_rw [inner_smul_right, mul_comm (M _)]
  exact integral_odd_mul_M (fun v => inner_neg_right _ _)

/-- Integrability of the leading contribution to the momentum. -/
theorem integrable_lead_smul (u : Vel) (θ : ℝ) :
    Integrable (fun v : Vel => (lead u θ v * M v) • v) := by
  have h (v : Vel) : sqrtM v * (sqrtM v * lead u θ v) = lead u θ v * M v := by
    rw [← mul_assoc, ← sq, sqrtM_sq, mul_comm]
  simpa only [h] using integrable_momentum (memLp_sqrtM_mul (temperate_lead u θ))

/-- The leading fluctuation prescribes the rescaled current `u`. -/
theorem integral_lead_smul (u : Vel) (θ : ℝ) :
    (∫ v : Vel, (lead u θ v * M v) • v) = u := by
  refine ext_inner_left ℝ fun w => ?_
  rw [← integral_inner (integrable_lead_smul u θ)]
  have h (v : Vel) : ⟪w, (lead u θ v * M v) • v⟫ =
      ⟪v, u⟫ * ⟪v, w⟫ * M v + (C v * θ * ⟪v, w⟫) * M v := by
    rw [inner_smul_right, real_inner_comm v w, lead]
    ring
  simp_rw [h]
  rw [integral_add, integral_inner_mul_inner_mul_M, integral_odd_mul_M, add_zero,
    real_inner_comm]
  · intro v
    simp only [C, norm_neg, inner_neg_left, mul_neg]
  · exact integrable_mul_M ((temperate_inner_right u).mul (temperate_inner_right w))
  · exact integrable_mul_M ((temperate_C.mul (Function.HasTemperateGrowth.const θ)).mul
      (temperate_inner_right w))

end BoltzmannBlowup.Fluid.Expansion
