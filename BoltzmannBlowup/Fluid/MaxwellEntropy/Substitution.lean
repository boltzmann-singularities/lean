module

public import BoltzmannBlowup.Fluid.Thermal.Basic
public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# Integration against a shifted Maxwellian

For the exact initial gas in `sec:regular`, the inverse velocity
change v = √τ u + w makes the density n the only prefactor in any
moment. This also gives the mass and momentum used in `eq:approx`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Expansion

variable {n τ : ℝ} {w : Vel}

/-- A Maxwellian with positive density and temperature is positive everywhere. -/
theorem maxwell_pos (hn : 0 < n) (hτ : 0 < τ) (w v : Vel) :
    0 < maxwell n w τ v := by
  exact mul_pos (mul_pos hn (Real.rpow_pos_of_pos hτ _)) (M_pos _)

private theorem jacobian (hτ : 0 < τ) :
    τ ^ (-(3:ℝ)/2) * (Real.sqrt τ)^3 = 1 := by
  have hs : (Real.sqrt τ)^3 = τ ^ ((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hτ.le]
    norm_num
  rw [hs,neg_div,Real.rpow_neg hτ.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hτ _).ne']

/-- Integration against a local Maxwellian reduces to the unit Gaussian with
affinely changed argument. Absolute integrability is part of the conclusion. -/
theorem maxwell_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℝ) (w : Vel) (hτ : 0 < τ) (f : Vel → E)
    (hf : Integrable (fun v => M v • f (Real.sqrt τ • v + w))) :
    Integrable (fun v => maxwell n w τ v • f v) ∧
    (∫ v, maxwell n w τ v • f v) = n • ∫ v, M v • f (Real.sqrt τ • v + w) := by
  let g (v : Vel) := M v • f (Real.sqrt τ • v + w)
  have hs := Real.sqrt_pos.mpr hτ
  have he : (fun v => maxwell n w τ v • f v) =
      fun v => (n * τ ^ (-(3:ℝ)/2)) • g ((Real.sqrt τ)⁻¹ • (v + -w)) := by
    funext v
    simp only [maxwell,g,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,neg_add_cancel_right,
      sub_eq_add_neg]
  rw [he]
  constructor
  · exact ((measurePreserving_add_right volume (-w)).integrable_comp_of_integrable
      (hf.comp_smul (inv_ne_zero hs.ne'))).smul _
  · rw [integral_smul, integral_add_right_eq_self (fun v => g ((Real.sqrt τ)⁻¹ • v)) (-w),
      Measure.integral_comp_inv_smul_of_nonneg volume g (hR := hs.le),
      show Module.finrank ℝ Vel = 3 by simp [Vel],smul_smul,mul_assoc,jacobian hτ,mul_one]

/-- The Maxwellian has exactly the density parameter as its mass. -/
theorem maxwell_mass (n : ℝ) (w : Vel) (hτ : 0 < τ) :
    Integrable (maxwell n w τ) ∧ mass (maxwell n w τ) = n := by
  simpa only [mass,smul_eq_mul,mul_one,integral_M] using
    maxwell_substitution n w hτ (fun _ => (1:ℝ)) (by simpa using integrable_M)

/-- Momentum is the mass times the prescribed mean velocity. -/
theorem maxwell_momentum (n : ℝ) (w : Vel) (hτ : 0 < τ) :
    Integrable (fun v => maxwell n w τ v • v) ∧
    (∫ v, maxwell n w τ v • v) = n • w := by
  have hk : Integrable (fun v : Vel => Real.sqrt τ • M v • v) :=
    integrable_M_smul.smul (Real.sqrt τ)
  have hl := integrable_M.smul_const w
  have he : (fun v => M v • (Real.sqrt τ • v + w)) =
      fun v => Real.sqrt τ • M v • v + M v • w := by
    funext v
    rw [smul_add,smul_comm (M v)]
  have hi : Integrable (fun v => M v • (Real.sqrt τ • v + w)) := he.symm ▸ hk.add hl
  obtain ⟨ha,hb⟩ := maxwell_substitution n w hτ (fun v => v) hi
  rw [he,integral_add hk hl,integral_smul,integral_M_smul,smul_zero,zero_add,
    integral_smul_const,integral_M,one_smul] at hb
  exact ⟨ha,hb⟩

end BoltzmannBlowup.Fluid.Thermal
