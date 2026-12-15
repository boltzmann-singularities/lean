module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Geometric

/-!
# Sharp power laws for the noncritical Gaussian velocity moments

Section 3, `eq:pulse`. Small growing moments see the axial time
window. At sufficiently high velocity orders, the twenty-four powers
of axial decay leave a further positive power, stopped only by the
physical spatial Gaussian.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {u : ℝ → ℕ → ℝ} {N : ℕ} {g c C τ : ℝ}
variable {T : ℝ} {f : ℝ → ℝ}

/-- Abstract rising-window case for a series satisfying the envelope,
after extracting a common factor τ⁻ᵖ. -/
theorem Envelope.rising (h : Envelope u N g c C)
    (hs : ∀ t < T, HasSum (fun i => u (T-t) (N+i)) (f t))
    {p k : ℕ} {a b D : ℝ} (ha : 0 < a) (ha' : a < 2) (hb : 0 < b)
    (hk : b < a*k) (hD : 0 < D)
    (hu : ∀ τ > 0, ∀ n ≥ N, τ^p * u τ n ≤ C * sc n b)
    (ht : ∀ τ > 0, ∀ n ≥ N, τ^k * (τ^p * u τ n) ≤ D * sc n (b-a*k))
    (hl : ∀ τ > 0, ∀ n ≥ N, 1/4 ≤ ratio a τ n → ratio a τ n ≤ 1 →
      c * sc n b ≤ τ^p * u τ n) :
    FocusTrace.Law T ((p:ℝ)+b/a) f := by
  obtain ⟨L,hL,hg⟩ := geometric_upper ha hb hk h.upper_pos hD
  refine law_of_scaled ⟨div_pos hb ha,c / sc 1 b,div_pos h.lower_pos (sc_pos _ _),L,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,covering ha N T] with t hit hw
  obtain ⟨n,hn,hw⟩ := hw
  have hτ := sub_pos.mpr hit
  have hx := (hs t hit).mul_left ((T-t)^p)
  have hp (i : ℕ) := mul_nonneg (pow_pos hτ p).le
    (h.nonneg _ hτ _ (Nat.le_add_right N i))
  refine ⟨geometric_lower ha hb h.lower_pos hx hp (i := n-N) hw ?_,
    hg N hτ hx hp (fun i => hu _ hτ _ (Nat.le_add_right N i))
      (fun i => ht _ hτ _ (Nat.le_add_right N i))⟩
  obtain ⟨h₁,h₂⟩ := hw.range ha'
  rw [Nat.add_sub_of_le hn]
  exact hl _ hτ n hn h₁ h₂

/-- The axial cutoff determines the growth below the second critical order. -/
theorem Envelope.axial (h : Envelope u N g c C)
    (hs : ∀ t < T, HasSum (fun i => u (T-t) (N+i)) (f t))
    (hg : 0 < g) (hg' : g < axialPower*24) :
    FocusTrace.Law T (g/axialPower) f := by
  have hk : g < axialPower * ((24:ℕ):ℝ) := by simpa only [Nat.cast_ofNat] using hg'
  simpa only [Nat.cast_zero,zero_add] using
    h.rising hs (p := 0) axial_pos powers.2.2 hg hk h.upper_pos
      (fun τ hτ n hn => by simpa only [pow_zero,one_mul] using h.short_upper τ hτ n hn)
      (fun τ hτ n hn => by
        simpa only [pow_zero,one_mul,residual,Nat.cast_ofNat] using h.long_upper τ hτ n hn)
      (fun τ hτ n hn _ hw => by
        simpa only [pow_zero,one_mul] using h.short_lower τ hτ n hn hw)

/-- When the residual power is positive the Gaussian cutoff controls the rate. -/
theorem Envelope.gaussian (h : Envelope u N g c C)
    (hs : ∀ t < T, HasSum (fun i => u (T-t) (N+i)) (f t))
    (hg : axialPower*24 < g) :
    FocusTrace.Law T (24 + residual g / velocityPower) f := by
  obtain ⟨k,hk⟩ := beyond g
  obtain ⟨D,hD,hu⟩ := h.far k
  have hk' : residual g < velocityPower * ((2*k:ℕ):ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hk
  simpa only [Nat.cast_ofNat] using
    h.rising hs (p := 24) powers.1 (powers.2.1.trans powers.2.2)
      (show 0 < residual g from sub_pos.mpr hg) hk' hD h.long_upper
      (fun τ hτ n hn => by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hu τ hτ n hn)
      (fun τ hτ n hn hl hh => h.long_lower τ hτ n hn (hl.trans (ratio_le hτ n)) hh)

variable {ε d m : ℝ} {S : Packets}

/-- Every strictly growing noncritical moment has a sharp two-sided
power law. This includes unboundedly high velocity orders. -/
theorem power_law (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T : ℝ)
    (hg : 0 < growth d m) (hc : growth d m ≠ axialPower*24) :
    FocusTrace.Law T (timePower d m) (moment m (series ε T S d N)) := by
  obtain ⟨_,_,h⟩ := envelope hN hε hm T
  have hs := fun t (ht : t < T) => (finite hN hε hm ht).2
  rcases hc.lt_or_gt with hl | hu
  · rw [timePower,ite_eq_left hl]
    exact h.axial hs hg hl
  · rw [timePower,ite_eq_right hu.not_gt]
    exact h.gaussian hs hu

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
