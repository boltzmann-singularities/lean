module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.LogSum

/-!
# The two logarithmic Gaussian moment laws

For `eq:pulse`, at growth zero the entire axial window contributes
terms of order one. At residual growth zero each shell between the
axial and Gaussian scales contributes order τ⁻²⁴.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {u : ℝ → ℕ → ℝ} {N : ℕ} {g c C τ : ℝ}
variable {T : ℝ} {f : ℝ → ℝ}

/-- At a critical growth order, extracting the indicated inverse power
of the flight time leaves a single logarithm. -/
def LogLaw (T : ℝ) (p : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * -Real.log (T-t) ≤ (T-t)^p * f t ∧ (T-t)^p * f t ≤ C * -Real.log (T-t)

/-- With zero growth, the first logarithmic transition occurs in the axial window. -/
theorem Envelope.first_critical (h : Envelope u N g c C)
    (hs : ∀ t < T, HasSum (fun i => u (T-t) (N+i)) (f t))
    (hg : g = 0) : LogLaw T 0 f := by
  subst g
  obtain ⟨D,hD,hu⟩ := upper_log axial_pos (show (0:ℕ) < 24 by decide)
    h.upper_pos h.upper_pos
  have hp := half_pos (steps_pos axial_pos)
  have hi := (count_top T).const_mul_atTop hp
  refine ⟨c * (steps axialPower/2),mul_pos h.lower_pos hp,D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,covering axial_pos N T,
    (count_top T).eventually (eventually_ge_atTop 1),
    hi.eventually (eventually_ge_atTop (N:ℝ))] with t ht hw hl hN
  obtain ⟨n,hn,hw⟩ := hw
  have hτ := sub_pos.mpr ht
  have hx := hs t ht
  rw [pow_zero,one_mul,mul_assoc]
  refine ⟨lower_count hx (fun i => h.nonneg _ hτ _ (Nat.le_add_right N i))
    (le_refl N) h.lower_pos ?_ (hw.prefix hN),hu hn hw hl hx ?_ ?_⟩
  · intro i hn' hi'
    have hr := (ratio_mono axial_pos hτ (Nat.le_of_lt_succ hi')).trans hw.small
    simpa only [sc,Real.rpow_zero,mul_one] using h.short_lower _ hτ _ hn' hr
  · intro i
    simpa only [sc,Real.rpow_zero,mul_one] using h.short_upper _ hτ _ (Nat.le_add_right N i)
  · intro i
    simpa only [residual,zero_sub,Nat.cast_ofNat] using
      h.long_upper _ hτ _ (Nat.le_add_right N i)

/-- With zero residual growth, the second transition is a logarithm
multiplying the full axial inverse power. -/
theorem Envelope.second_critical (h : Envelope u N g c C)
    (hs : ∀ t < T, HasSum (fun i => u (T-t) (N+i)) (f t))
    (hg : g = axialPower * 24) : LogLaw T 24 f := by
  have hr : residual g = 0 := sub_eq_zero.mpr hg
  obtain ⟨B,hB,hb⟩ := h.far 1
  obtain ⟨D,hD,hu⟩ := upper_log powers.1 (show (0:ℕ) < 2 by decide)
    h.upper_pos hB
  have hp := half_pos (sub_pos.mpr steps_gap)
  have hi := (count_top T).const_mul_atTop hp
  refine ⟨c * ((steps velocityPower - steps axialPower)/2),mul_pos h.lower_pos hp,D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,covering axial_pos N T,covering powers.1 N T,
    (count_top T).eventually (eventually_ge_atTop 1),
    hi.eventually (eventually_ge_atTop 1)] with t ht hm hn hl hN
  obtain ⟨m,hm,hw⟩ := hm
  obtain ⟨n,hn,hv⟩ := hn
  have hτ := sub_pos.mpr ht
  have hx := (hs t ht).mul_left ((T-t)^24)
  have h₀ (i : ℕ) := mul_nonneg (pow_pos hτ 24).le
    (h.nonneg _ hτ _ (Nat.le_add_right N i))
  have hcount := hv.between hw hN
  rw [mul_assoc]
  refine ⟨lower_count hx h₀ (R := n+1) (hm.trans (Nat.le_succ m)) h.lower_pos ?_ ?_,
    hu hn hv hl hx ?_ ?_⟩
  · intro i h₁ h₂
    have ha := hw.large.le.trans (ratio_mono axial_pos hτ h₁)
    have hy := (ratio_mono powers.1 hτ (Nat.le_of_lt_succ h₂)).trans hv.small
    simpa only [hr,sc,Real.rpow_zero,mul_one] using
      h.long_lower _ hτ _ (Nat.le_add_right N i) ((by norm_num : (1:ℝ)/4 ≤ 1).trans ha) hy
  · rw [Nat.add_sub_add_right]
    exact hcount
  · intro i
    simpa only [hr,sc,Real.rpow_zero,mul_one] using h.long_upper _ hτ _ (Nat.le_add_right N i)
  · intro i
    simpa only [hr,zero_sub,Nat.cast_ofNat,Nat.cast_one,mul_one] using
      hb _ hτ _ (Nat.le_add_right N i)

variable {S : Packets} {d m ε : ℝ}

/-- The two boundary laws of the real moment scale. -/
theorem logarithms (hN : Tail.Controls S d N) (hε : 0 < ε) (hm : 0 ≤ m) (T : ℝ) :
    (growth d m = 0 → LogLaw T 0 (moment m (series ε T S d N))) ∧
    (growth d m = axialPower * 24 → LogLaw T 24 (moment m (series ε T S d N))) := by
  obtain ⟨_,_,h⟩ := envelope hN hε hm T
  have hs := fun t (ht : t < T) => (finite hN hε hm ht).2
  exact ⟨h.first_critical hs,h.second_critical hs⟩

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
