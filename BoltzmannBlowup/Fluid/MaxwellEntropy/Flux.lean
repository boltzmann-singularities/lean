module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Balance

/-!
# Energy and energy flux of the shifted Maxwellian

For the expansion in `sec:regular`, the second moment and its flux
are evaluated exactly. After the change to a centered Gaussian, the
isotropic covariance contributes one extra thermal factor to the
flux, in addition to the transported mean energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Expansion

private theorem mean_energy (w : Vel) (s : ℝ) :
    Integrable (fun v => M v * (‖s • v + w‖^2/2)) ∧
    (∫ v, M v * (‖s • v + w‖^2/2)) = (‖w‖^2 + 3*s^2)/2 := by
  have h₁ := (integrable_norm_pow_mul_M 2).const_mul (s^2/2)
  have h₂ := (integrable_mul_M (temperate_inner_right w)).const_mul s
  have h₃ := integrable_M.const_mul (‖w‖^2/2)
  have he (v : Vel) : M v * (‖s • v + w‖^2/2) =
      s^2/2 * (‖v‖^2 * M v) + s * (⟪v,w⟫ * M v) + ‖w‖^2/2 * M v := by
    rw [norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  simp_rw [he]
  refine ⟨(h₁.add h₂).add h₃,?_⟩
  have h := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at h
  rw [h,integral_add h₁ h₂,integral_const_mul,integral_norm_sq_mul_M,
    integral_const_mul,integral_odd_mul_M (fun v => inner_neg_left v w),
    integral_const_mul,integral_M]
  ring

private theorem vector_weight {f : Vel → ℝ} (hf : Function.HasTemperateGrowth f) :
    Integrable (fun v => (f v * M v) • v) := by
  have h (v : Vel) : sqrtM v * (sqrtM v * f v) = f v * M v := by
    rw [← mul_assoc,← sq,sqrtM_sq,mul_comm]
  simpa only [h] using integrable_momentum (memLp_sqrtM_mul hf)

private theorem covariance (w : Vel) :
    Integrable (fun v : Vel => (⟪v,w⟫ * M v) • v) ∧
      (∫ v : Vel, (⟪v,w⟫ * M v) • v) = w := by
  have hi := vector_weight (temperate_inner_right w)
  refine ⟨hi,ext_inner_left ℝ fun y => ?_⟩
  rw [← integral_inner hi]
  have h (v : Vel) : ⟪y,(⟪v,w⟫ * M v) • v⟫ = ⟪v,y⟫ * ⟪v,w⟫ * M v := by
    rw [inner_smul_right,real_inner_comm y]
    ring
  simp_rw [h]
  exact integral_inner_mul_inner_mul_M y w

private theorem odd_flux (w : Vel) (s : ℝ) :
    Integrable (fun v : Vel => ((s^2 * ‖v‖^2 + ‖w‖^2) * M v) • v) ∧
    (∫ v : Vel, ((s^2 * ‖v‖^2 + ‖w‖^2) * M v) • v) = 0 := by
  have hi := vector_weight (((Function.HasTemperateGrowth.const (s^2)).mul
    (Function.hasTemperateGrowth_norm_sq Vel)).add (Function.HasTemperateGrowth.const (‖w‖^2)))
  simp only [Pi.add_apply,Pi.mul_apply] at hi
  refine ⟨hi,ext_inner_left ℝ fun y => ?_⟩
  rw [← integral_inner hi,inner_zero_right]
  have h (v : Vel) : ⟪y,((s^2 * ‖v‖^2 + ‖w‖^2) * M v) • v⟫ =
      ((s^2 * ‖v‖^2 + ‖w‖^2) * ⟪y,v⟫) * M v := by
    rw [inner_smul_right]
    ring
  simp_rw [h]
  exact integral_odd_mul_M (fun v => by rw [norm_neg,inner_neg_right,mul_neg])

private theorem mean_flux (w : Vel) (s : ℝ) :
    Integrable (fun v => M v • ((‖s • v + w‖^2/2) • (s • v + w))) ∧
    (∫ v, M v • ((‖s • v + w‖^2/2) • (s • v + w))) = ((‖w‖^2 + 5*s^2)/2) • w := by
  obtain ⟨hi,he⟩ := mean_energy w s
  obtain ⟨hj,hf⟩ := odd_flux w s
  obtain ⟨hk,hg⟩ := covariance w
  let a (v : Vel) := (M v * (‖s • v + w‖^2/2)) • w
  let b (v : Vel) := (s/2) • ((s^2 * ‖v‖^2 + ‖w‖^2) * M v) • v
  let c (v : Vel) := (s^2) • (⟪v,w⟫ * M v) • v
  have ha : Integrable a := hi.smul_const w
  have hb : Integrable b := hj.smul (s/2)
  have hc : Integrable c := hk.smul (s^2)
  have h (v : Vel) :
      M v • ((‖s • v + w‖^2/2) • (s • v + w)) = a v + b v + c v := by
    unfold a b c
    rw [norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,mul_pow,sq_abs]
    module
  simp_rw [h]
  refine ⟨(ha.add hb).add hc,?_⟩
  have h₁ := integral_add (ha.add hb) hc
  simp only [Pi.add_apply] at h₁
  rw [h₁,integral_add ha hb]
  unfold a b c
  rw [integral_smul_const,he,integral_smul,hf,smul_zero,add_zero,integral_smul,hg]
  module

/-- Kinetic energy equals half the mass times squared mean speed plus
the sum of the three thermal variances. -/
theorem maxwell_energy (n : ℝ) (w : Vel) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun v => maxwell n w τ v * (‖v‖^2/2)) ∧
    (∫ v, maxwell n w τ v * (‖v‖^2/2)) = n * (‖w‖^2 + 3*τ)/2 := by
  obtain ⟨hi,he⟩ := mean_energy w (Real.sqrt τ)
  obtain ⟨ha,hb⟩ := maxwell_substitution n w hτ (fun v => ‖v‖^2/2) hi
  simp only [smul_eq_mul,he,Real.sq_sqrt hτ.le] at hb
  exact ⟨ha,hb.trans (by ring)⟩

/-- The exact Maxwellian energy flux used in the cancellation at order zero. -/
theorem maxwell_energy_flux (n : ℝ) (w : Vel) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun v => (maxwell n w τ v * ‖v‖^2/2) • v) ∧
    (∫ v, (maxwell n w τ v * ‖v‖^2/2) • v) = (n * (‖w‖^2 + 5*τ)/2) • w := by
  obtain ⟨hi,he⟩ := mean_flux w (Real.sqrt τ)
  obtain ⟨ha,hb⟩ := maxwell_substitution n w hτ (fun v => (‖v‖^2/2) • v) hi
  rw [he,Real.sq_sqrt hτ.le,smul_smul n] at hb
  simpa only [smul_smul,mul_div_assoc] using And.intro ha hb

/-- Substituting the prepared density and temperature leaves no quadratic
power of the expansion parameter in the energy flux. -/
theorem maxwell_energy_flux_expansion (u : Vel) (θ : ℝ) {z : ℝ} (ht : 0 < 1 + z*θ) :
    (∫ v, (maxwell (1-z*θ) (z • u) (1+z*θ) v * ‖v‖^2/2) • v) =
      (5*z/2 + z^3*(‖u‖^2 - 5*θ^2)/2 - z^4*θ*‖u‖^2/2) • u := by
  rw [(maxwell_energy_flux (1-z*θ) (z • u) ht).2,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    smul_smul]
  congr 1
  ring

/-- Exact initial density and normalized current before the kinetic evolution. -/
theorem initial_moments {ε a : ℝ} (he : 0 < ε) (u : Vel → Vel) (ψ : Vel → ℝ) (x : Vel)
    (ht : 0 < 1 + ε*(a*ψ x)) :
    mass (initial ε u ψ a x) = 1 - ε*(a*ψ x) ∧
      ε⁻¹ • (∫ v, initial ε u ψ a x v • v) = (1 - ε*(a*ψ x)) • u x := by
  refine ⟨(maxwell_mass _ _ ht).2,?_⟩
  unfold initial
  rw [(maxwell_momentum _ _ ht).2,smul_comm ε⁻¹,inv_smul_smul₀ he.ne']

end BoltzmannBlowup.Fluid.Thermal
