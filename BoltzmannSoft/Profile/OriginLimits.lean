module

public import BoltzmannSoft.Profile.Rescaling
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Scalar limits along the zero characteristic

Section 2.5. For `eq:loss` (1.3), the derivative at zero velocity has gain-minus-loss
form. The same scalar argument applies to (2.10) in three dimensions
and to the planar profile in the remark after §2.6.

Main declarations `RadialScale.derivative_limit` and `RadialScale.ratio_limit`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft.RadialScale

/-- The change τ ↦ 1−τ carries the right limit at zero to the left limit at one. -/
theorem tendsto_time :
    Tendsto (fun τ : ℝ => 1 - τ) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sub_zero] using
      (show Tendsto (fun τ : ℝ => 1 - τ) (𝓝[>] 0) (𝓝 (1 - 0)) from
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
  · filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    exact sub_lt_self _ hτ

variable {C A : ℝ} {ν g u : ℝ → ℝ}

/-- A positive scaled limit gives divergence to positive infinity. -/
theorem atTop_of_positive_limit (hC : 0 < C) (hA : 0 < A)
    (hν : Tendsto (fun t => ν t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto ν (𝓝[<] 1) atTop := by
  have h := (scale_atTop hC).comp tendsto_remaining_time
  refine (hν.pos_mul_atTop hA h).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

/-- A negative scaled limit gives divergence to negative infinity. -/
theorem atBot_of_negative_limit (hC : 0 < C) (hA : A < 0)
    (hν : Tendsto (fun t => ν t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto ν (𝓝[<] 1) atBot := by
  have h := (scale_atTop hC).comp tendsto_remaining_time
  refine (hν.neg_mul_atTop hA h).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

/-- The gain estimate at the left endpoint of each moving slab suffices. -/
theorem gain_limit (hC : 0 < C)
    (hg : ∀ η : ℝ, 0 < η → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      |g (1 - τ)| ≤ η * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ)) :
    Tendsto (fun t => g t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  filter_upwards [tendsto_remaining_time.eventually (hg _ (mul_pos (half_pos hη) hC)),
    tendsto_remaining_time.eventually ((scale_atTop hC).eventually
      (eventually_gt_atTop 0))] with t h hp
  rw [sub_sub_cancel] at h
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp]
  refine lt_of_le_of_lt ((div_le_iff₀ hp).mpr ?_) (half_lt_self hη)
  rw [scale, ← mul_assoc]
  exact h

/-- The scaled derivative along the zero characteristic, with the exact
coefficient inherited from the leading loss and the terminal gas value. -/
theorem derivative_limit (hc : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 (u 1)))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (g t - u t * ν t) t)
    (hν : Tendsto (fun t => ν t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 A))
    (hg : Tendsto (fun t => g t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => deriv u t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 (-(u 1 * A))) := by
  have h := hg.sub (hc.mul hν)
  rw [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [(he t ht).deriv, sub_div, mul_div_assoc]

/-- Equivalent form of an asymptotic with nonzero coefficient. -/
theorem ratio_limit (hA : A ≠ 0)
    (h : Tendsto (fun t => ν t / scale C (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 A)) :
    Tendsto (fun τ : ℝ => ν (1 - τ) / (A * scale C τ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h' := (h.comp tendsto_time).div_const A
  rw [div_self hA] at h'
  refine h'.congr' (Eventually.of_forall fun τ => ?_)
  simp only [Function.comp_apply, sub_sub_cancel, ← div_mul_eq_div_div, mul_comm A]

end BoltzmannSoft.RadialScale
