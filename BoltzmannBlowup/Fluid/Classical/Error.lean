module

public import BoltzmannBlowup.Fluid.Classical.Scheme

/-!
# Error control for the scalar-damped iteration

In §5 (`eq:control`) the Lipschitz estimate on a weighted ball yields
a geometrically decreasing error, using the time weight from the mild
construction. The damping factor is one divided by one plus the normalised
current error budget.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Derivative of the exponential majorant used in the mild estimates. -/
def increment (T K s : ℝ) : ℝ := K * timeWeight T s * Mild.clock T K s

/-- Integrability of the clock increment. -/
theorem increment_integrable {t : ℝ} (ht : 0 ≤ t) (T K : ℝ) :
    IntegrableOn (increment T K) (Icc 0 t) :=
  IntegrableOn.mul_continuousOn ((Gain.integrableOn_timeWeight T 0 t).const_mul K)
    (Mild.clock_continuous ht T K) isCompact_Icc

/-- Exact integral of the exponential majorant. -/
theorem integral_increment {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (K : ℝ) :
    (∫ s in Icc 0 t, increment T K s) = Mild.clock T K t - 1 :=
  Mild.clock_integral hT ht K

/-- Scalar damping at level `B` with error budget `e`. -/
def damp (B e : ℝ) : ℝ := B / (B + e)

/-- Scalar damping is a contraction. -/
theorem damp_le {B e : ℝ} (hB : 0 < B) (he : 0 ≤ e) : |damp B e| ≤ 1 := by
  rw [damp, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact le_add_of_nonneg_right he

/-- Damping projects the current input to the common weighted ball with
at most a factor two loss in its distance to the true solution. -/
theorem damp_estimate {B e a b w : ℝ} (hB : 0 < B) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hb : |b| ≤ B * w) (ha : |a - b| ≤ e * w) :
    |damp B e * a| ≤ B * w ∧ |damp B e * a - b| ≤ 2 * e * w := by
  have hp : 0 < B + e := by positivity
  constructor
  · rw [damp, abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hp]
    have h : |a| ≤ (B + e) * w := by
      rw [add_mul, ← sub_add_cancel a b]
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (add_comm ..))
    exact (mul_le_mul_of_nonneg_left h hB.le).trans_eq (by ring)
  · have h : damp B e * a - b = (B * (a - b) - e * b) / (B + e) := by
      unfold damp
      field_simp
      ring
    rw [h, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_nonneg he]
    refine (add_le_add (mul_le_mul_of_nonneg_left ha hB.le)
      (mul_le_mul_of_nonneg_left hb he)).trans ?_
    nlinarith only [show 0 ≤ e ^ 2 * w by positivity]

/-- A rate four times the signed Lipschitz constant absorbs both the
damping loss and the geometric reduction. -/
def rate (ε B C : ℝ) : ℝ := 4 * ((ε ^ 2)⁻¹ * (4 * B * C))

variable {ε T S B C η : ℝ} {F P g : Gas}

/-- Error estimate for a single update with controlled input and fresh data. -/
theorem error_step (h : Mild.KernelBounds ε T S C) (hε : 0 < ε) (hT : 0 ≤ T)
    (hB : 0 < B) (hF : Mild.Solution ε T S B F) (hP : Mild.Weighted ε T S B P)
    (hη : 0 ≤ η)
    (he : ∀ t ∈ Icc 0 S, ∀ x v, |P t x v - F t x v| ≤
      2 * (η * Mild.clock T (rate ε B C) t) * envelope ε T t x v)
    (hg : ∀ x v, |g 0 x v - F 0 x v| ≤ η / 2 * envelope ε T 0 x v)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x v : Vel) :
    |update ε g P t x v - F t x v| ≤ η / 2 * Mild.clock T (rate ε B C) t *
      envelope ε T t x v := by
  let K := rate ε B C
  let W := envelope ε T t x v
  have hf := h.signed_source hε hB.le hF.weighted
  have hp := h.signed_source hε hB.le hP
  have hfree : |free ε g t x v - free ε F t x v| ≤ η / 2 * W := by
    have hh := hg (freeX ε (-t) x v) v
    rw [show -t = 0 - t by ring, Gain.envelope_flight] at hh
    simpa only [zero_sub, free, shift, W] using hh
  have hi : |Mild.transportIntegral ε (Mild.signed ε P - Mild.signed ε F) t x v| ≤
      η / 2 * W * (Mild.clock T K t - 1) := by
    rw [← integral_increment hT ht.1 K, ← integral_const_mul, ← Real.norm_eq_abs,
      Mild.transportIntegral]
    refine norm_integral_le_of_norm_le
      ((increment_integrable ht.1 T K).const_mul (η / 2 * W)) ?_
    filter_upwards [Mild.ae_regularTimes T t] with s hs
    have hs' : s ∈ Mild.regularTimes T S := ⟨⟨hs.1.1,hs.1.2.trans ht.2⟩,hs.2⟩
    have hc := Mild.clock_pos T (rate ε B C) s
    rw [Real.norm_eq_abs]
    refine (h.signed_lipschitz hB.le hP hF.weighted hs' (by positivity)
      (he s hs'.1 (freeX ε (s-t) x v)) v).trans_eq ?_
    rw [Gain.envelope_flight]
    unfold W increment K rate
    ring
  rw [← update_solution hF ht x v]
  simp only [update, Pi.add_apply]
  rw [add_sub_add_comm, Mild.transportIntegral_sub hp hf ε ht]
  refine (abs_add_le _ _).trans ((add_le_add hfree hi).trans_eq ?_)
  unfold W K
  ring

end BoltzmannBlowup.Fluid.Classical
