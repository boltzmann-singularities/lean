module

public import BoltzmannBlowup.Fluid.FocusTrace.Cells

/-!
# Last active scale at the origin

In the variables of `eq:pulse`, a packet hitting the centre at time t
must satisfy T−t ≤ 16 r^α. We locate the last packet for which
T−t ≤ r^α. Four further steps already suffice to absorb the constant 16.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

open Pulse

variable {ε T t d s : ℝ} {S : Packets} {n N : ℕ}

/-- The time exponent is strictly greater than one. -/
theorem alpha_gt_one : 1 < α := by norm_num [α,κ,β]

/-- Later shells have shorter focusing windows. -/
theorem window_antitone : Antitone focusWindow := by
  intro m n h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [focusWindow,focusWindow,sc_add]
  exact mul_le_of_le_one_right (sc_nonneg _ _) (sc_le_one _ (by linarith [alpha_gt_one]))

/-- The last full shell window brackets the time to focus. -/
theorem window_index (N : ℕ) (T : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ n ≥ N, focusWindow (n+1) < T-t ∧ T-t ≤ focusWindow n := by
  have ht : T - focusWindow N < T := sub_lt_self _ (sc_pos _ _)
  have hz : Tendsto focusWindow atTop (𝓝 0) :=
    tendsto_sc_zero (by linarith [alpha_gt_one])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
    with t h₁ h₂
  have h : ∃ n, focusWindow n < T-t := (hz.eventually_lt_const (sub_pos.mpr h₁)).exists
  have hi := Nat.find_spec h
  have hN : N < Nat.find h := lt_of_not_ge fun hle =>
    hi.not_ge ((by linarith only [h₂] : T-t ≤ focusWindow N).trans (window_antitone hle))
  cases he : Nat.find h with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,by rwa [← he],?_⟩
    exact le_of_not_gt (Nat.find_min h (by omega))

/-- Any packet seen at zero position has a short flight. -/
theorem active_window (hε : 0 < ε) (ht : t < T) {v : Vel} (h : Active ε T n t 0 v) :
    T-t ≤ 16 * focusWindow n := by
  have hd := (div_pos (sub_pos.mpr ht) hε).le
  have hl := h.length
  rw [Y,freeX,zero_add,norm_smul_of_nonneg hd] at hl
  have hu := (mul_le_mul_of_nonneg_left (h.speed hε).1 hd).trans hl
  rw [velScale,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hε.ne'] at hu
  rw [focusWindow,show -α = (β-1)-(1+κ) by unfold α; ring,
    ← sc_div,← mul_div_assoc,le_div_iff₀ (sc_pos _ _)]
  linarith only [hu]

/-- Bound the overlap of windows using α > 1. -/
private theorem window_shift (n : ℕ) :
    16 * focusWindow (n+5) ≤ focusWindow (n+1) := by
  have hm : sc 4 (-α) ≤ (1:ℝ)/16 := by
    refine (sc_le _ (show -α ≤ -1 by linarith [alpha_gt_one])).trans ?_
    rw [← sc_inv, sc_one]
    norm_num
  rw [show n+5 = n+1+4 by omega, focusWindow, focusWindow, sc_add]
  linarith only [mul_le_mul_of_nonneg_left hm (sc_nonneg (n+1) (-α))]

/-- At the centre the full series agrees with an explicit finite sum. -/
theorem pulse_at_origin (hε : 0 < ε) (hn : N ≤ n)
    (hl : focusWindow (n+1) < T-t) (S : Packets) (d : ℝ) :
    pulse ε T S d N t 0 = cut ε T S d N (n+5-N) t 0 := by
  have ht : t < T := sub_pos.mp ((sc_pos _ _).trans hl)
  funext v
  refine tsum_eq_sum (f := fun k => cell ε T S d (N+k) t 0 v) (s := Finset.range (n+5-N)) ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have hmk : n+5 ≤ N+k := by omega
  by_contra hh
  exact hl.not_ge ((active_window hε ht (active_of_cell hh)).trans
    ((mul_le_mul_of_nonneg_left (window_antitone hmk) (by norm_num : (0:ℝ) ≤ 16)).trans
      (window_shift n)))

/-- Up to the focus the only velocity slice which may have an infinite
moment is the central slice at the focusing time. -/
theorem pulse_integrable (hN : ReadyFrom S N) (hε : 0 < ε) (d : ℝ) (ht : t ≤ T)
    (x : Vel) (hx : t ≠ T ∨ x ≠ 0) (j : ℕ) :
    Integrable (weighted j (pulse ε T S d N) t x) := by
  have hev : ∀ᶠ n in atTop, ∀ v, ¬Active ε T n t x v := by
    rcases ht.eq_or_lt with he | he
    · subst t
      have h : 0 < ‖x‖ := norm_pos_iff.mpr (hx.resolve_left (not_not.mpr rfl))
      have hz : Tendsto (fun n => 8 * sc n (β-1)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_sc_zero (by norm_num [β] : β-1 < 0)).const_mul 8
      filter_upwards [hz.eventually_lt_const h] with n hn v hv
      exact hn.not_ge (by simpa only [Y,freeX,sub_self,zero_div,zero_smul,add_zero] using hv.length)
    filter_upwards [eventually_no_position hε he ‖x‖] with n hn using
      fun v => hn x v le_rfl
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hev
  have h := integrable_finsetSum (Finset.range J)
    (f := fun k => weighted j (cell ε T S d (N+k)) t x)
    (fun k _ => cell_integrable (hN.add k) hε T d t x j)
  refine h.congr (ae_of_all _ fun v => ?_)
  simp only [weighted,← Finset.mul_sum]
  congr 1
  refine (tsum_eq_sum (f := fun k => cell ε T S d (N+k) t x v) (s := Finset.range J) ?_).symm
  intro k hk
  rw [Finset.mem_range] at hk
  exact not_ne_iff.mp fun h => hJ (N+k) (by omega) v (active_of_cell h)

end BoltzmannBlowup.Fluid.FocusTrace
