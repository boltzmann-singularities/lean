module

public import BoltzmannBlowup.Fluid.Renormalized.Dissipation
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Entropy control of the density and velocity moments

For Remark 4, `sec:conclude`, `young` yields both a first-moment
tail estimate via the second moment and control at high amplitudes.
These bounds apply to approximate solutions as well as to the limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {a δ : ℝ}

/-- Convex duality for the entropy density relative to M. -/
theorem young (v : Vel) (ha : 0 ≤ a) (r : ℝ) :
    a * r ≤ entropyTerm v a + M v * (Real.exp r - 1) := by
  have hv := M_pos v
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    unfold entropyTerm
    linarith only [mul_nonneg hv.le (Real.exp_pos r).le]
  · have hb := mul_pos hv (Real.exp_pos r)
    have hs := Moments.entropy_support v hb h
    have he : Real.log (M v * Real.exp r / M v) = r := by
      rw [mul_div_cancel_left₀ _ hv.ne', Real.log_exp]
    rw [Moments.logRatio,entropyTerm,he] at hs
    linarith only [hs]

/-- For arbitrary small coefficient in front of the entropy, it suffices
to retain a fixed multiple of M in the density estimate. -/
theorem density_dom (v : Vel) (ha : 0 ≤ a) (hδ : 0 < δ) :
    a ≤ δ * entropyTerm v a + δ * Real.exp δ⁻¹ * M v := by
  have h := mul_le_mul_of_nonneg_left (young v ha δ⁻¹) hδ.le
  rw [mul_left_comm, mul_inv_cancel₀ hδ.ne',mul_one] at h
  linarith only [h, mul_nonneg hδ.le (M_pos v).le]

/-- The Maxwellian is bounded by its central value. -/
theorem maxwell_le (v : Vel) : M v ≤ M 0 := by
  unfold M
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two))
    (by positivity)

/-- Uniformly large amplitudes are controlled by the entropy alone. -/
theorem large_amplitude (hδ : 0 < δ) :
    ∃ A > (0:ℝ), ∀ v a, A ≤ a → a ≤ δ * entropyTerm v a := by
  let b := δ/2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨2 * (b * Real.exp b⁻¹ * M 0),mul_pos zero_lt_two
    (mul_pos (by positivity) (M_pos _)),fun v a ha => ?_⟩
  have hc : 0 ≤ b * Real.exp b⁻¹ := by positivity
  have hh := density_dom v ((show 0 ≤ 2 * (b * Real.exp b⁻¹ * M 0)
    from mul_nonneg zero_le_two (mul_nonneg hc (M_pos _).le)).trans ha) hb
  have hk := mul_le_mul_of_nonneg_left (maxwell_le v) hc
  unfold b at hh hk ha
  linarith only [hh,hk,ha]

/-- The shifted Maxwellian appearing in the estimate of the second moment. -/
def tail (v : Vel) := M v * Real.exp (bracket v ^ (2:ℝ) / 4)

/-- Nonnegativity of the velocity error. -/
theorem tail_pos (v : Vel) : 0 < tail v := mul_pos (M_pos _) (Real.exp_pos _)

/-- This adjusted Gaussian retains integrable velocity decay. -/
theorem tail_integrable : Integrable tail := by
  have he (v : Vel) : tail v = (sqrtM 0 * Real.exp (1/4)) * sqrtM v := by
    rw [tail,← sqrtM_sq,Real.rpow_two,bracket_sq,sq,mul_assoc,
      mul_comm (_ * Real.exp (1/4)) (sqrtM v)]
    congr 1
    rw [sqrtM_eq,sqrtM_eq,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,
      Real.exp_zero,mul_one,mul_assoc,← Real.exp_add]
    ring_nf
  rw [show tail = _ from funext he]
  exact integrable_sqrtM.const_mul _

/-- The second velocity weight is admissible in the entropy bound. -/
theorem energy_dom (v : Vel) (ha : 0 ≤ a) :
    bracket v ^ (2:ℝ) * |a| ≤ 4 * (entropyTerm v a + tail v) := by
  rw [abs_of_nonneg ha]
  unfold tail
  linarith only [young v ha (bracket v ^ (2:ℝ) / 4), M_pos v]

end BoltzmannBlowup.Fluid.Renormalized
