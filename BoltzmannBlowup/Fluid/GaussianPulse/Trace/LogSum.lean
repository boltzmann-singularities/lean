module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Count

/-!
# Geometric summation at a critical order

For the Gaussian pulse `eq:pulse`, a zero growth exponent leaves
a bounded term per active shell and a geometric series beyond the
last one. A lower estimate on a fixed fraction of the active shells
then suffices for a sharp logarithmic law.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {a A B s τ : ℝ} {k N n : ℕ}

private theorem decreasing (ha : 0 < a) (hk : 0 < k) :
    -(a*k) < 0 := neg_lt_zero.mpr (mul_pos ha (by exact_mod_cast hk))

private theorem after_window (h : Window a τ n) (hN : N ≤ n) (hB : 0 < B)
    {f : ℕ → ℝ} (ht : ∀ i, τ^k * f i ≤ B * sc (N+i) (-(a*k))) (j : ℕ) :
    f (j + (n+1-N)) ≤ B * sc j (-(a*k)) := by
  have hτ := (sc_pos _ _).trans h.next
  have hh := ht (j + (n+1-N))
  rw [show N + (j + (n+1-N)) = j + (n+1) by omega,sc_add,← mul_assoc,
    ← neg_mul,← sc_pow (n+1),neg_mul] at hh
  refine (mul_le_mul_iff_right₀ (pow_pos hτ k)).mp (hh.trans ?_)
  rw [mul_comm (τ^k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sc_nonneg _ _) h.next.le _)
    (mul_nonneg hB.le (sc_nonneg _ _))

/-- A bounded number of geometric tails and a bounded contribution per
shell yield the logarithmic upper estimate. -/
theorem upper_log (ha : 0 < a) (hk : 0 < k) (hA : 0 < A) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ {N n : ℕ} {s τ : ℝ} {f : ℕ → ℝ}, N ≤ n → Window a τ n →
    1 ≤ -Real.log τ → HasSum f s → (∀ i, f i ≤ A) →
    (∀ i, τ^k * f i ≤ B * sc (N+i) (-(a*k))) → s ≤ C * -Real.log τ := by
  let R := ∑' j, B * sc j (-(a*k))
  have hR : 0 ≤ R := tsum_nonneg (fun _ => mul_nonneg hB.le (sc_nonneg _ _))
  have h₀ := steps_pos ha
  refine ⟨A * (steps a + 1) + R,by positivity,?_⟩
  intro N n s τ f hn hw hl hs hu ht
  have htail : (∑' j, f (j + (n+1-N))) ≤ R :=
    ((summable_nat_add_iff _).mpr hs.summable).tsum_le_tsum
      (after_window hw hn hB ht) ((summable_sc (decreasing ha hk)).mul_left B)
  have hpre : (∑ i ∈ Finset.range (n+1-N), f i) ≤ A * (steps a + 1) * -Real.log τ := by
    refine (Finset.sum_le_card_nsmul _ _ A (fun i _ => hu i)).trans ?_
    rw [Finset.card_range,nsmul_eq_mul,mul_comm _ A,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    have hn' : ((n+1-N:ℕ):ℝ) ≤ (n:ℝ) + 1 := by
      exact_mod_cast Nat.sub_le (n+1) N
    linarith only [hn',(hw.count ha).1,hl]
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add (n+1-N),add_mul]
  exact add_le_add hpre (htail.trans (le_mul_of_one_le_right hR hl))

/-- Sum matching lower estimates over one interval of indices. -/
theorem lower_count {f : ℕ → ℝ} {L R : ℕ} (hs : HasSum f s)
    (hp : ∀ i, 0 ≤ f i) (hN : N ≤ L) (hA : 0 < A)
    (hl : ∀ i, L ≤ N+i → N+i < R → A ≤ f i) {x : ℝ} (hx : x ≤ ((R-L:ℕ):ℝ)) :
    A * x ≤ s := by
  let J := Finset.Ico (L-N) (R-N)
  have hcount : J.card = R-L := by
    unfold J
    rw [Nat.card_Ico]
    omega
  have hsum := hs.summable.sum_le_tsum J (fun i _ => hp i)
  rw [hs.tsum_eq] at hsum
  refine le_trans ?_ ((Finset.sum_le_sum (s := J) (f := fun _ => A)
    (g := f) (fun i hi => ?_)).trans hsum)
  · rw [Finset.sum_const,hcount,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx hA.le
  · obtain ⟨hl',hr'⟩ := Finset.mem_Ico.mp hi
    exact hl i (by omega) (by omega)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
