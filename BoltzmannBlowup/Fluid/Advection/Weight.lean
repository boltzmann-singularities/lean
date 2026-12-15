module

public import BoltzmannBlowup.Fluid.Advection.Kernel
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# An exponential time weight for the temperature iteration

For §2 (`sec:regular`), `damping_small` makes the integral of the
inverse Gaussian scale arbitrarily small after exponential damping.
`weighted_integral` applies this choice on every initial subinterval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection


/-- Damped norm of the differentiated heat kernel. -/
def damped (n : ℕ) (r : ℝ) := (spread r)⁻¹ * Real.exp (-(n * r))

/-- The cost for the whole slab at the specified exponential weight. -/
def cost (S : ℝ) (n : ℕ) := ∫ r in Icc 0 S, damped n r

variable {S t : ℝ}

private theorem inv_spread_integrable (hS : 0 ≤ S) :
    IntegrableOn (fun r => (spread r)⁻¹) (Icc 0 S) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (-(1/2:ℝ))) (Icc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine (hi.integrable.const_mul (Real.sqrt 6)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [spread,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6),
    Real.rpow_neg hr.1,← Real.sqrt_eq_rpow,mul_inv]

/-- Positivity of the damped norm. -/
theorem damped_nonneg (n : ℕ) (r : ℝ) : 0 ≤ damped n r := by
  unfold damped spread
  positivity

private theorem damped_measurable (n : ℕ) : Measurable (damped n) := by
  unfold damped spread
  fun_prop

private theorem damped_le (n : ℕ) :
    ∀ᵐ r ∂volume.restrict (Icc 0 S), ‖damped n r‖ ≤ (spread r)⁻¹ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_of_nonneg (damped_nonneg _ _),damped]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hr.1)))

/-- Integrability of the damped norm up to both endpoints. -/
theorem damped_integrable (hS : 0 ≤ S) (n : ℕ) : IntegrableOn (damped n) (Icc 0 S) :=
  (inv_spread_integrable hS).integrable.mono' (damped_measurable n).aestronglyMeasurable
    (damped_le n)

/-- Arbitrarily small iteration cost at sufficiently strong damping. -/
theorem damping_small (hS : 0 < S) (C : ℝ) : ∃ n : ℕ, C * cost S n ≤ 1 / 2 := by
  have ht : Tendsto (cost S) atTop (𝓝 0) := by
    have hz : ∀ᵐ r ∂volume.restrict (Icc 0 S), Tendsto (fun n => damped n r) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rcases hr.1.eq_or_lt with he|he
      · subst r
        simp [damped,spread]
      have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const he)
      simpa only [Function.comp_def,mul_zero,damped] using hl.const_mul (spread r)⁻¹
    unfold cost
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 S))
        (F := damped) (f := fun _ => 0) (fun r => (spread r)⁻¹)
        (fun n => (damped_measurable n).aestronglyMeasurable)
        (inv_spread_integrable hS.le) damped_le hz)
  have hl := ht.const_mul C
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).exists
  exact ⟨n,hn.le⟩

/-- Bound for the time integral with the exponential weight. The estimate
on the integrand is needed only before the upper endpoint. -/
theorem weighted_integral (ht : t ∈ Icc 0 S) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : ∀ s ∈ Ico 0 t,
      |g s| ≤ (spread (t - s))⁻¹ * B * Real.exp (n * s)) :
    |∫ s in Icc 0 t, g s| ≤ B * Real.exp (n * t) * cost S n := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (damped_integrable ht.1 n)
  have hr : IntegrableOn (fun s => damped n (t - s)) (Icc 0 t) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp
    simpa only [sub_zero,sub_self] using (hi.comp_sub_left t).symm
  have he : (∫ s in Icc 0 t, damped n (t - s)) = ∫ r in Icc 0 t, damped n r := by
    simp_rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hr.integrable.const_mul (B * Real.exp (n * t)))
    ?_).trans ?_
  · rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [Real.norm_eq_abs]
    refine (hg s hs).trans_eq ?_
    unfold damped
    rw [show (n:ℝ) * s = n * t + -(n * (t - s)) by ring,Real.exp_add]
    ring
  · rw [integral_const_mul,he]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2))
        (ae_of_all _ (damped_nonneg n)) (damped_integrable (ht.1.trans ht.2) n))
      (by positivity)

end BoltzmannBlowup.Fluid.Thermal.Advection
