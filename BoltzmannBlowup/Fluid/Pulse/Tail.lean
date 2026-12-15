module

public import BoltzmannBlowup.Fluid.Pulse.Limits

/-!
# Bounds uniform in the upper truncation

In `eq:data` the smallness parameter is the tail of a geometric series.
Here we pass the pointwise and integrated estimates to every partial sum,
and obtain convergence in the transported supremum weight from the same
tail.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T d : ℝ} {S : Packets} {N : ℕ}

/-- Geometric remainder for the shells starting at N. -/
def tail (N : ℕ) := ∑' k, rate (k+N)

/-- Nonnegativity of the remainder. -/
theorem tail_nonneg (N : ℕ) : 0 ≤ tail N := tsum_nonneg fun _ => (rate_pos _).le

/-- The remainder vanishes as the start of the sum goes to infinity. -/
theorem tail_zero : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add rate

/-- Uniform smallness for each fixed constant. -/
theorem tail_small (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N in atTop, C * tail N ≤ δ := by
  have h := tail_zero.const_mul C
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hδ)

/-- A finite sum of rates lies below the corresponding complete tail. -/
theorem rate_le_tail (N J : ℕ) : ∑ k ∈ Finset.range J, rate (N+k) ≤ tail N := by
  simpa only [tail, Nat.add_comm N] using
    ((summable_nat_add_iff N).mpr rate_sum).sum_le_tsum (Finset.range J)
      (fun k _ => (rate_pos _).le)

/-- Summation in a pointwise weight. -/
theorem partial_bound {f : ℕ → ℝ} {C w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w)
    (N J : ℕ) (hf : ∀ k, f k ≤ C * rate (N+k) * w) :
    ∑ k ∈ Finset.range J, f k ≤ C * tail N * w := by
  refine (Finset.sum_le_sum fun k _ => hf k).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate_le_tail _ _) hC) hw

/-- Partial sums have the same pointwise rate with the shell factor replaced
by the tail. -/
theorem Packets.cut_value (S : Packets) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128)
    {j : ℝ} (hj : 0 ≤ j) (hm : power d 0 + (1+κ)*j ≤ -γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ReadyFrom S N → ∀ J t x v,
      cut ε T S d N J t x v ≤ C * tail N * narrow ε T j t x v := by
  obtain ⟨C,hC,h⟩ := S.value_rate hε T hd hj hm
  exact ⟨C,hC,fun N hN J t x v =>
    partial_bound hC.le (narrow_pos _ _ _ _ _ _).le N J (fun k => h _ (hN.add k) t x v)⟩

/-- Uniform smallness of the gradient of the truncated series. -/
theorem Packets.cut_gradient (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ReadyFrom S N → ∀ J i t x v,
      |dx (cut ε T S d N J) i t x v| ≤ C * tail N * narrow ε T decayQ t x v := by
  obtain ⟨C,hC,h⟩ := S.dx_rate hε T hl hd
  refine ⟨C,hC,fun N hN J i t x v => ?_⟩
  rw [hN.dx_cut]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (partial_bound hC.le (narrow_pos _ _ _ _ _ _).le N J (fun k => h _ (hN.add k) i t x v))

/-- Partial sums of the weighted mass. -/
theorem Packets.cut_moment (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ReadyFrom S N → ∀ J t,
      Integrable (phaseWeight 2 (cut ε T S d N J t)) (volume.prod volume) ∧
      phaseNorm 2 (cut ε T S d N J t) ≤ C * tail N := by
  obtain ⟨C,hC,h⟩ := S.moment_rate hε T hl hd
  refine ⟨C,hC,fun N hN J t => ?_⟩
  have hp := phase_finite (F := fun k => cell ε T S d (N+k) t)
    (a := fun k => C * rate (N+k)) (I := Finset.range J) (j := 2)
    (hN.cut_smooth ε T d J t).continuous (fun _ _ => rfl) (fun k _ => h _ (hN.add k) t)
  rw [← Finset.mul_sum] at hp
  exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left (rate_le_tail _ _) hC.le)⟩

/-- Partial sums of the weighted gradient integral. -/
theorem Packets.cut_gradient_moment (S : Packets) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ReadyFrom S N → ∀ J i t,
      Integrable (phaseWeight (7/4) (dx (cut ε T S d N J) i t)) (volume.prod volume) ∧
      phaseNorm (7/4) (dx (cut ε T S d N J) i t) ≤ C * tail N := by
  obtain ⟨C,hC,h⟩ := S.gradient_moment_rate hε T hl hd
  refine ⟨C,hC,fun N hN J i t => ?_⟩
  have hp := phase_finite (F := fun k => dx (cell ε T S d (N+k)) i t)
    (a := fun k => C * rate (N+k)) (I := Finset.range J) (j := 7/4)
    (dx_smooth (hN.cut_smooth ε T d J t) i).continuous (hN.dx_cut _ _ _ _ _ _)
    (fun k _ => h _ (hN.add k) i t)
  rw [← Finset.mul_sum] at hp
  exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left (rate_le_tail _ _) hC.le)⟩

/-- Removing the upper cutoff in the transported weighted supremum. -/
theorem ReadyFrom.cut_converges (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J in atTop, ∀ t x v, pulse ε T S d N t x v - cut ε T S d N J t x v ≤
      η * narrow ε T decayP t x v := by
  obtain ⟨C,_,h⟩ := S.cut_value hε T hd (by norm_num [decayP]) (margin_value hl)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tail_small C hη)
  filter_upwards [eventually_ge_atTop K] with J hJ t x v
  obtain ⟨I,hI,hi⟩ := ((eventually_ge_atTop J).and
    (eventually_cut_velocity hε T S d N ‖v‖)).exists
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hI
  have hN' : ReadyFrom S (N+J) :=
    fun n hn => hN n ((Nat.le_add_right N J).trans hn)
  rw [← hi t x v le_rfl, cut, Finset.sum_range_add, cut, add_sub_cancel_left]
  simp only [← Nat.add_assoc]
  exact (h _ hN' L t x v).trans (mul_le_mul_of_nonneg_right (hK _ (by omega))
    (narrow_pos _ _ _ _ _ _).le)

end BoltzmannBlowup.Fluid.Pulse
