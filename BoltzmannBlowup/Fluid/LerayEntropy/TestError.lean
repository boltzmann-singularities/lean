module

public import BoltzmannBlowup.Fluid.LerayEntropy.Fiber
public import BoltzmannBlowup.Fluid.LerayEntropy.Reverse

/-!
# The linear test and its error at one space-time point

For Remark 4 of `sec:conclude`, the velocity integral of the
normalized source differs from the rate paired with a collision
jump by at most a fixed multiple of the entropy budget.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

open Pressure (D)

variable {ε t B : ℝ} {F : Gas} {x : Vel} {ψ W : Vel → ℝ}

/-- Integration of an absolute pointwise error bound. -/
theorem test_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g b : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : Integrable b μ) (he : ∀ᵐ x ∂μ, |f x - g x| ≤ b x) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, b x ∂μ := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (hf.sub hg).abs hb he)

/-- Measurability of the centered density cutoff. -/
theorem beta_meas : Measurable beta := by unfold beta; fun_prop

/-- Measurability of its derivative. -/
theorem gamma_meas : Measurable gamma := by unfold gamma; fun_prop

/-- Compact velocity tests give square-integrable Maxwellian multiples. -/
theorem weighted_mem (hw : Korn.Kernel W) : MemLp (weighted W) 2 volume :=
  (continuous_sqrtM.mul hw.smooth.continuous).memLp_of_hasCompactSupport
    (hw.compact.mul_left (f := sqrtM))

namespace Fiber

private theorem linear_reverse (h : Fiber ε F t x) (hw : Korn.Kernel W) :
    (∫ p, pairLinear (rate ε F t x) p * W p.1 ∂collisionVolume) =
      -(1/2:ℝ) * ∫ p, rate ε F t x p * Spectral.jump (weighted W) p ∂collisionVolume := by
  rw [reverse_pair (w := weighted W) h.meas h.collision
    (continuous_sqrtM.mul hw.smooth.continuous).measurable (weighted_mem hw)]
  rw [← mul_assoc,← integral_const_mul]
  refine integral_congr_ae <| ae_of_all _ fun p => ?_
  simp only [pairLinear,weighted]
  ring

/-- The leading source moment is minus half the jump moment, up to an entropy error. -/
theorem source_error (h : Fiber ε F t x) (hw : Korn.Kernel W) (hB : ∀ v, |W v| ≤ B) :
    |(∫ v, (ε^2)⁻¹ * Renormalized.source gamma F t (x,v) * W v) -
      -(1/2:ℝ) * (∫ p, rate ε F t x p * Spectral.jump (weighted W) p ∂collisionVolume)| ≤
      B * budget ε (fluct ε F t x) (rate ε F t x) := by
  have hm : AEStronglyMeasurable (fun p : Pair => W p.1) collisionVolume :=
    (hw.smooth.continuous.comp continuous_fst).aestronglyMeasurable
  have hd : ∀ᵐ p ∂collisionVolume, ‖W p.1‖ ≤ B := ae_of_all _ (fun p => hB _)
  have hf := h.pair_int.mul_bdd hm hd
  have hg := (linear_int h.collision).mul_bdd hm hd
  obtain ⟨hb,hb'⟩ := cost_integral h.phase h.collision ε
  have he : (∫ p, pairSource ε F t x p * W p.1 ∂collisionVolume) =
      (∫ v, (ε^2)⁻¹ * Renormalized.source gamma F t (x,v) * W v) := by
    rw [integral_prod _ hf]
    refine integral_congr_ae ?_
    filter_upwards [h.pair_source] with v hv
    rw [integral_mul_const,hv]
  rw [← he,← h.linear_reverse hw,← hb',← integral_const_mul]
  refine test_error hf hg (hb.const_mul B) ?_
  filter_upwards [h.error_ae] with p hp
  rw [← sub_mul,abs_mul,mul_comm |pairSource _ _ _ _ _ - _|]
  exact mul_le_mul (hB _) hp (abs_nonneg _) ((abs_nonneg _).trans (hB p.1))

/-- The streaming moment is twice the fluctuation moment, up to an entropy error. -/
theorem transport_error (h : Fiber ε F t x) (hw : Korn.Kernel W) (hB : ∀ v, |W v| ≤ B) :
    |(∫ v, Renormalized.normalized beta F t (x,v) / ε * W v) -
       2 * (∫ v, fluct ε F t x v * weighted W v)| ≤
      B * budget ε (fluct ε F t x) (rate ε F t x) := by
  have hf := hw.mul_int ((h.normalized_int normalizer beta_meas).div_const ε)
  have hg := (h.phase.integrable_mul (weighted_mem hw)).const_mul 2
  have he := h.pos
  have hb := (abs_nonneg _).trans (hB 0)
  have hi := (h.phase.integrable_sq.const_mul ε).const_mul B
  rw [← integral_const_mul]
  refine (test_error hf hg hi ?_).trans ?_
  · filter_upwards [h.nonneg] with v hv
    change |_ * W v - 2 * (_ * (sqrtM v * W v))| ≤ B * (ε * _ ^ 2)
    rw [← mul_assoc,← mul_assoc,mul_right_comm 2 (fluct _ _ _ _ _) (sqrtM _),
      ← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul (hB _) (transport_bound he hv) (abs_nonneg _) hb
  rw [integral_const_mul,integral_const_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ he.le) hb
  exact le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end Fiber

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
