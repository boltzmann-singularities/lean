module

public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# The macroscopic error from the fluctuation error

In §2 (`sec:regular`, `eq:approx`) the pointwise velocity L² comparison
gives the desired density and current error by Cauchy–Schwarz.
The main result is `moment_comparison`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

private theorem integral_abs_mul_le {f g : Vel → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    (∫ v : Vel, |f v| * |g v|) ≤
      Real.sqrt (∫ v, (f v) ^ 2) * Real.sqrt (∫ v, (g v) ^ 2) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := volume)
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h

/-- Mass is a bounded functional of norm one on the fluctuation space. -/
theorem mass_error {g : Vel → ℝ} (hg : MemLp g 2 volume) :
    |∫ v : Vel, sqrtM v * g v| ≤ Real.sqrt (∫ v, g v ^ 2) := by
  have h := norm_integral_le_integral_norm (μ := volume) (fun v => sqrtM v * g v)
  simp only [Real.norm_eq_abs, abs_mul] at h
  refine (h.trans (integral_abs_mul_le memLp_sqrtM hg)).trans_eq ?_
  simp only [sqrtM_sq, integral_M, Real.sqrt_one, one_mul]

/-- Uniform continuity bound for the rescaled momentum. -/
theorem current_error {g : Vel → ℝ} (hg : MemLp g 2 volume) :
    ‖∫ v : Vel, (sqrtM v * g v) • v‖ ≤
      Real.sqrt 3 * Real.sqrt (∫ v, g v ^ 2) := by
  have h (v : Vel) : ‖(sqrtM v * g v) • v‖ = |‖v‖ * sqrtM v| * |g v| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg v)]
    ring
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [h]
  refine (integral_abs_mul_le memLp_norm_mul_sqrtM hg).trans_eq ?_
  simp only [mul_pow, sqrtM_sq, integral_norm_sq_mul_M]

/-- Isolate the fluctuation error after removing the density variation. -/
theorem mass_decomposition (ε : ℝ) (u : Vel) (θ : ℝ) {g : Vel → ℝ}
    (hg : MemLp g 2 volume) :
    mass (fun v => M v + ε * sqrtM v * g v) - 1 + ε * θ =
      ε * ∫ v, sqrtM v * (g v - sqrtM v * lead u θ v) := by
  have hi : Integrable (fun v => sqrtM v * g v) := memLp_sqrtM.integrable_mul hg
  have hid (v : Vel) :
      sqrtM v * (g v - sqrtM v * lead u θ v) =
        sqrtM v * g v - lead u θ v * M v := by
    rw [mul_sub, ← mul_assoc, ← sq, sqrtM_sq, mul_comm (M v)]
  simp_rw [mass, mul_assoc ε, hid]
  rw [integral_add integrable_M (hi.const_mul ε), integral_M, integral_const_mul,
    integral_sub hi (integrable_mul_M (temperate_lead u θ)), integral_lead_mul_M]
  ring

/-- Isolate the fluctuation error after removing the fluid velocity. -/
theorem current_decomposition {ε : ℝ} (hε : 0 < ε) (u : Vel) (θ : ℝ)
    {g : Vel → ℝ} (hg : MemLp g 2 volume) :
    ε⁻¹ • (∫ v : Vel, (M v + ε * sqrtM v * g v) • v) - u =
      ∫ v : Vel, (sqrtM v * (g v - sqrtM v * lead u θ v)) • v := by
  have hi := integrable_momentum hg
  have hid (v : Vel) :
      sqrtM v * (g v - sqrtM v * lead u θ v) =
        sqrtM v * g v - lead u θ v * M v := by
    rw [mul_sub, ← mul_assoc, ← sq, sqrtM_sq, mul_comm (M v)]
  simp_rw [add_smul, mul_assoc ε, mul_smul ε, hid, sub_smul]
  have hi' : Integrable (fun v => ε • (sqrtM v * g v) • v) := hi.smul ε
  rw [integral_add integrable_M_smul hi', integral_M_smul, zero_add, integral_smul,
    inv_smul_smul₀ hε.ne', integral_sub hi (integrable_lead_smul u θ), integral_lead_smul]

/-- Uniform transfer from a squared velocity L² error to density and current. -/
theorem moment_comparison :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε : ℝ} {g : Vel → ℝ} {u : Vel} {θ E : ℝ},
      0 < ε → Continuous g → Integrable (fun v => (g v) ^ 2) → 0 ≤ E →
      (∫ v, (g v - sqrtM v * lead u θ v) ^ 2) ≤ E →
      |mass (fun v => M v + ε * sqrtM v * g v) - 1 + ε * θ| ≤
        K * ε * Real.sqrt E ∧
      ‖ε⁻¹ • (∫ v : Vel, (M v + ε * sqrtM v * g v) • v) - u‖ ≤ K * Real.sqrt E := by
  refine ⟨Real.sqrt 3, by positivity, ?_⟩
  intro ε g u θ E hε hc hi _ hE
  have hg := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi
  have he : MemLp (fun v => g v - sqrtM v * lead u θ v) 2 volume :=
    hg.sub (memLp_sqrtM_mul (temperate_lead u θ))
  constructor
  · rw [mass_decomposition ε u θ hg, abs_mul, abs_of_pos hε]
    exact mul_le_mul
      (le_mul_of_one_le_left hε.le (Real.one_le_sqrt.mpr (by norm_num)))
      ((mass_error he).trans (Real.sqrt_le_sqrt hE)) (abs_nonneg _) (by positivity)
  · rw [current_decomposition hε u θ hg]
    exact (current_error he).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity))

end BoltzmannBlowup.Fluid.Expansion
