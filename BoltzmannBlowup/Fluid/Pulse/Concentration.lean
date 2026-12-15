module

public import BoltzmannBlowup.Fluid.Pulse.TransverseMass
public import BoltzmannBlowup.Fluid.Pulse.MomentSums

/-!
# Divergence of the free density at the origin

For the negative density exponent in `sec:conclude`, an arbitrarily
high fixed shell gives a lower bound throughout a final time interval.
All other contributions are nonnegative. This avoids choosing the
shell as a function of time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d : ℝ} {n N : ℕ} {S : Packets}

/-- A single admissible shell has nonnegative density. -/
theorem Ready.rho_cell_nonneg (hn : Ready S n) (hε : 0 < ε)
    (T : ℝ) (hd : d ≤ 1/128) (t : ℝ) (x : Vel) :
    0 ≤ rho (cell ε T S d n) t x :=
  integral_nonneg fun v => hn.cell_nonneg hε hd T t x v

/-- Comparison of the complete density with any shell in the series. -/
theorem ReadyFrom.rho_cell_le (hN : ReadyFrom S N) (hε : 0 < ε) (ht : t < T)
    (hd : d ≤ 1/128) (hn : N ≤ n) (x : Vel) :
    rho (cell ε T S d n) t x ≤ rho (pulse ε T S d N) t x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨J,hJ,h⟩ := ((eventually_gt_atTop k).and
    (eventually_rho_cut hε ht S d N x)).exists
  rw [← h.eq_of_nhds,hN.rho_cut hε]
  exact Finset.single_le_sum (f := fun j => rho (cell ε T S d (N+j)) t x)
    (fun j _ => (hN.add j).rho_cell_nonneg hε T hd t x) (Finset.mem_range.mpr hJ)

/-- Uniform lower bound from a single large shell, valid right up to T. -/
theorem Packets.rho_cell_lower (S : Packets) (hd : d ≤ 1/128) (hε : 0 < ε)
    (T : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ t < T, T-t ≤ focusWindow n →
    c * sc n (-d) ≤ rho (cell ε T S d n) t 0 := by
  obtain ⟨c,hc,h⟩ := transverse_mass
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [S.eventually_ready,eventually_core_lower S hd] with n hn hl t ht hτ
  let L := displacement T t n
  have hL : 0 ≤ L ∧ L ≤ sc n β := short_displacement ht.le hτ
  rw [rho_cell hε,smul_zero,div_mul_eq_mul_div, mul_div_assoc]
  apply h ((hn.combined_sample d L).integrable 0)
  · exact fun w => hn.core_nonneg hd (flight n L 0 w)
  · intro w hw
    have hu : gate n (flight n L 0 w) = 1 := mask_zero hL.1 hL.2 hw
    simpa only [combined,hu,one_mul] using hl (flight n L 0 w)

/-- The free density diverges at the origin in the concentration branch. -/
theorem ReadyFrom.concentration (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) :
    Tendsto (fun t => rho (pulse ε T S (densityPower false) N) t 0) (𝓝[<] T) atTop := by
  let d := densityPower false
  have hd : d ≤ 1/128 := densityPower_upper false
  obtain ⟨c,hc,h⟩ := S.rho_cell_lower hd hε T
  have hu : Tendsto (fun n => c * sc n (-d)) atTop atTop :=
    (tendsto_sc (by norm_num [d,densityPower] : 0 < -d)).const_mul_atTop hc
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_ge_atTop N).and
    (h.and (hu.eventually (eventually_ge_atTop M)))).exists
  have hτ : T - focusWindow n < T := sub_lt_self _ (sc_pos _ _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hτ)]
    with t ht ht'
  exact h₂.trans ((h₁ t ht (by linarith)).trans (hN.rho_cell_le hε ht hd hn 0))

end BoltzmannBlowup.Fluid.Pulse
