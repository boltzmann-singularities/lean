module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Window

/-!
# The power law in an active Gaussian-pulse window

For `eq:pulse`, remove any common inverse power of the remaining time,
then sum the rising and falling geometric bounds at the window where
they meet. A single shell in that window witnesses sharpness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {a b A B τ s : ℝ} {k : ℕ}

private theorem scale_upper (hτ : 0 < τ) (ha : 0 < a) (hb : 0 < b) (hk : b < a*k) :
    (τ^k) ^ ((a*k-b)/(a*k)) = τ^k * τ^(-(b/a)) := by
  have hk' : 0 < (k:ℝ) := pos_of_mul_pos_right (hb.trans hk) ha.le
  rw [← Real.rpow_natCast,← Real.rpow_mul hτ.le,← Real.rpow_add hτ]
  congr 1
  field_simp
  ring

/-- The time law from above uses two estimates valid at all scales,
one increasing and one decreasing. -/
theorem geometric_upper (ha : 0 < a) (hb : 0 < b) (hk : b < a*k)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) {τ s : ℝ} {f : ℕ → ℝ}, 0 < τ → HasSum f s →
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ A * sc (N+i) b) →
      (∀ i, τ^k * f i ≤ B * sc (N+i) (b-a*k)) → s ≤ C * τ^(-(b/a)) := by
  obtain ⟨C,hC,hs⟩ := Gap.geometric (sub_pos.mpr hk) (sub_lt_self _ hb) hA hB
  refine ⟨C,hC,?_⟩
  intro N τ s f hτ hf hp hu ht
  have h₀ (i : ℕ) := mul_nonneg (pow_pos hτ k).le (hp i)
  have hh := hs N (pow_pos hτ k) (hf.mul_left (τ^k)) (fun i => by
    rw [abs_of_nonneg (h₀ i),sub_sub_cancel, mul_comm A, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu i) (pow_pos hτ k).le) (fun i => by
    rw [abs_of_nonneg (h₀ i),neg_sub]
    exact ht i)
  rw [scale_upper hτ ha hb hk,mul_left_comm] at hh
  exact (mul_le_mul_iff_right₀ (pow_pos hτ k)).mp ((le_abs_self _).trans hh)

/-- Matching geometric lower bound using just one summand in the active window. -/
theorem geometric_lower (ha : 0 < a) (hb : 0 < b) (hA : 0 < A)
    {f : ℕ → ℝ} (hf : HasSum f s) (hp : ∀ i, 0 ≤ f i) {n i : ℕ}
    (hw : Window a τ n) (hl : A * sc n b ≤ f i) :
    A / sc 1 b * τ^(-(b/a)) ≤ s := by
  have h := hf.summable.le_tsum i (fun j _ => hp j)
  rw [hf.tsum_eq] at h
  refine le_trans ?_ (hl.trans h)
  have hs := sc_pos 1 b
  refine (mul_le_mul_of_nonneg_left (hw.lower ha hb) (div_pos hA hs).le).trans_eq ?_
  field_simp

private theorem unscale (hτ : 0 < τ) (p : ℕ) (q c : ℝ) :
    τ^p * (c * τ^(-((p:ℝ)+q))) = c * τ^(-q) := by
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hτ]
  ring_nf

/-- Reintroduce a common inverse power of the remaining time. -/
theorem law_of_scaled {p : ℕ} {T q : ℝ} {f : ℝ → ℝ}
    (h : FocusTrace.Law T q (fun t => (T-t)^p * f t)) :
    FocusTrace.Law T ((p:ℝ)+q) f := by
  obtain ⟨hq,c,hc,C,hC,h⟩ := h
  refine ⟨by positivity,c,hc,C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with t ht hx
  have hτ := sub_pos.mpr ht
  constructor
  · rw [← mul_le_mul_iff_right₀ (pow_pos hτ p),unscale hτ]
    exact hx.1
  · rw [← mul_le_mul_iff_right₀ (pow_pos hτ p),unscale hτ]
    exact hx.2

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
