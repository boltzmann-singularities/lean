module

public import BoltzmannBlowup.Fluid.MaxwellEntropy.Substitution
public import BoltzmannBlowup.Fluid.Entropy

/-!
# Local entropy of an arbitrary positive Maxwellian

The formula used in the choice of parameters in `sec:conclude`.
It holds for every positive density and temperature and any mean
velocity. The velocity integral is absolutely convergent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Expansion

variable {n τ : ℝ} {w : Vel}

/-- Entropy per unit volume in terms of density, mean velocity and temperature. -/
def entropyDensity (n : ℝ) (w : Vel) (τ : ℝ) :=
  n * Real.log n - n + 1 + n / 2 * (‖w‖^2 + 3 * (τ - 1 - Real.log τ))

private theorem log_M (v : Vel) :
    Real.log (M v) = Real.log ((2 * Real.pi) ^ (-(3:ℝ)/2)) - ‖v‖^2 / 2 := by
  rw [M,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
  ring

private theorem log_pullback (hn : 0 < n) (w : Vel) (hτ : 0 < τ) (v : Vel) :
    Real.log (maxwell n w τ (Real.sqrt τ • v + w) / M (Real.sqrt τ • v + w)) =
    Real.log n - 3 / 2 * Real.log τ + ‖w‖^2 / 2 + Real.sqrt τ * ⟪v,w⟫ +
      ((τ-1)/2) * ‖v‖^2 := by
  have hr := (Real.sqrt_pos.mpr hτ).ne'
  have hq := (Real.rpow_pos_of_pos hτ (-(3:ℝ)/2)).ne'
  rw [Real.log_div (maxwell_pos hn hτ w _).ne' (M_pos _).ne',maxwell,
    add_sub_cancel_right,inv_smul_smul₀ hr,Real.log_mul (mul_ne_zero hn.ne' hq) (M_pos _).ne',
    Real.log_mul hn.ne' hq,Real.log_rpow hτ,log_M,log_M,norm_add_sq_real,
    real_inner_smul_left,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hτ.le]
  ring

private theorem gaussian_polynomial (w : Vel) (a b c : ℝ) :
    Integrable (fun v => M v * (a + b * ⟪v,w⟫ + c * ‖v‖^2)) ∧
    (∫ v, M v * (a + b * ⟪v,w⟫ + c * ‖v‖^2)) = a + c * 3 := by
  have ha := integrable_M.const_mul a
  have hb := (integrable_mul_M (temperate_inner_right w)).const_mul b
  have hc := (integrable_norm_pow_mul_M 2).const_mul c
  have he (v : Vel) : M v * (a + b * ⟪v,w⟫ + c * ‖v‖^2) =
      a * M v + b * (⟪v,w⟫ * M v) + c * (‖v‖^2 * M v) := by ring
  simp_rw [he]
  refine ⟨(ha.add hb).add hc,?_⟩
  have hab := integral_add (ha.add hb) hc
  simp only [Pi.add_apply] at hab
  rw [hab,integral_add ha hb,integral_const_mul,integral_M,
    integral_const_mul,integral_odd_mul_M (fun v => inner_neg_left v w),
    integral_const_mul,integral_norm_sq_mul_M]
  ring

/-- The exact entropy identity for the shifted Maxwellian, with absolute
integrability before the velocity average. -/
theorem maxwell_entropy_density (hn : 0 < n) (w : Vel) (hτ : 0 < τ) :
    Integrable (fun v => entropyTerm v (maxwell n w τ v)) ∧
      (∫ v, entropyTerm v (maxwell n w τ v)) = entropyDensity n w τ := by
  let f (v : Vel) := Real.log (maxwell n w τ v / M v)
  have hpoly := gaussian_polynomial w
    (Real.log n - 3 / 2 * Real.log τ + ‖w‖^2 / 2) (Real.sqrt τ) ((τ-1)/2)
  have hf : Integrable (fun v => M v • f (Real.sqrt τ • v + w)) := by
    simpa only [smul_eq_mul,f,log_pullback hn w hτ] using! hpoly.1
  obtain ⟨hi,he⟩ := maxwell_substitution n w hτ f hf
  simp only [smul_eq_mul,f,log_pullback hn w hτ,hpoly.2] at hi he
  obtain ⟨hj,hk⟩ := maxwell_mass n w hτ
  unfold mass at hk
  refine ⟨(hi.sub hj).add integrable_M,?_⟩
  unfold entropyTerm
  have he' := integral_add (hi.sub hj) integrable_M
  simp only [Pi.sub_apply] at he'
  rw [he',integral_sub hi hj,he,hk,integral_M,entropyDensity]
  ring

end BoltzmannBlowup.Fluid.Thermal
