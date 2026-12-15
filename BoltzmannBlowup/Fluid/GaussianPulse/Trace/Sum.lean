module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Envelope

/-!
# Summing the physical Gaussian moment series

For `eq:pulse`, every pre-focus shell series can be integrated with
any nonnegative order of velocity weight. In particular the real-valued
integral statements do not rely on an undefined velocity integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {u : ℝ → ℕ → ℝ} {N : ℕ} {g c C τ : ℝ}

/-- Some further even power beats the residual growth. -/
theorem beyond (g : ℝ) : ∃ k : ℕ, residual g < velocityPower * (2*k) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (residual g / velocityPower)
  rw [div_lt_iff₀ powers.1, mul_comm] at hk
  exact ⟨k,hk.trans_le (mul_le_mul_of_nonneg_left
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) powers.1.le)⟩

/-- A tail of a decreasing geometric series. -/
theorem summable_tail {a : ℝ} (ha : a < 0) (N : ℕ) :
    Summable (fun i => sc (N+i) a) :=
  (summable_sc ha).comp_injective
    (show Function.Injective (fun i => N+i) from fun _ _ h => Nat.add_left_cancel h)

/-- At any positive remaining time the full series is summable. -/
theorem Envelope.summable (h : Envelope u N g c C) (hτ : 0 < τ) :
    Summable (fun i => u τ (N+i)) := by
  obtain ⟨k,hk⟩ := beyond g
  obtain ⟨D,_,hd⟩ := h.far k
  refine Summable.of_nonneg_of_le (fun i => h.nonneg τ hτ (N+i) (Nat.le_add_right _ _))
    (fun i => ?_) (((summable_tail (sub_neg.mpr hk) N).mul_left D).div_const
      (τ^(2*k) * τ^24))
  rw [le_div_iff₀ (by positivity),mul_comm,mul_assoc]
  exact hd τ hτ (N+i) (Nat.le_add_right _ _)

private theorem integrate_tsum {F : ℕ → Vel → ℝ} (hi : ∀ i, Integrable (F i))
    (hp : ∀ i v, 0 ≤ F i v) (hs : Summable (fun i => ∫ v, F i v)) :
    Integrable (fun v => ∑' i, F i v) ∧
    HasSum (fun i => ∫ v, F i v) (∫ v, ∑' i, F i v) := by
  refine ⟨⟨AEStronglyMeasurable.tsum (fun i => (hi i).1),?_⟩,
    hasSum_integral_of_summable_integral_norm hi ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono (fun v => eNorm_tsum_le_tsum_eNorm
        (f := fun i => F i v))) ?_
    have he (i : ℕ) : (∫⁻ v, ‖F i v‖ₑ) = ENNReal.ofReal (∫ v, F i v) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall (hp i))]
      exact lintegral_congr_ae (.of_forall fun v => Real.eNorm_of_nonneg (hp i v))
    rw [lintegral_tsum (fun i => (hi i).aemeasurable.eNorm)]
    simp only [he]
    exact hs.tsum_ofReal_lt_top
  · simpa only [Real.norm_of_nonneg (hp _ _)] using hs

variable {ε T d m : ℝ} {S : Packets}

/-- Fubini for the weighted velocity series, also applicable at zero
remaining time when the growth exponent is negative. -/
theorem integrate (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m)
    (hs : Summable (fun i => terms ε T S d m τ (N+i))) :
    Integrable (weighted m (series ε T S d N) (T-τ)) ∧
    HasSum (fun i => terms ε T S d m τ (N+i))
      (moment m (series ε T S d N) (T-τ)) := by
  let F (i : ℕ) := weighted m (shell ε T S d (N+i)) (T-τ)
  have hi (i : ℕ) : Integrable (F i) := term_integrable (hN.valid i) hε hm T d _
  have hp (i : ℕ) (v : Vel) : 0 ≤ F i v :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hN.nonneg hε (Nat.le_add_right N i) T _ _ _)
  have he : weighted m (series ε T S d N) (T-τ) = (fun v => ∑' i, F i v) := by
    funext v
    simp only [F,weighted,series,tsum_mul_left]
  rw [moment,he]
  exact integrate_tsum hi hp hs

/-- All central moments are finite before the focus. -/
theorem finite (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m)
    {t : ℝ} (ht : t < T) : Integrable (weighted m (series ε T S d N) t) ∧
    HasSum (fun i => terms ε T S d m (T-t) (N+i)) (moment m (series ε T S d N) t) := by
  obtain ⟨c,C,h⟩ := envelope hN hε hm T
  simpa only [sub_sub_cancel] using integrate hN hε hm (h.summable (sub_pos.mpr ht))

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
