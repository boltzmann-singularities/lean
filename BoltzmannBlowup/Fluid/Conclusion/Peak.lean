module

public import BoltzmannBlowup.Fluid.Pulse.Main
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# A divergent first moment of the spatial supremum

The observation after the discussion of previous works in §1 holds
on both branches. On a selected shell the incoming velocities cost
one factor of the shell speed, while its mass at the centre only
costs the density power. See the packet estimates in `sec:inverse`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

/-- First velocity moment taken after the spatial supremum. -/
def peakMoment (f : Vel → Vel → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ⨆ x, ENNReal.ofReal (bracket v * |f x v|)

/-- The observation on the initial data in §1, with the global Maxwellian removed. -/
def Heavy (F : Gas) : Prop := peakMoment (fun x v => F 0 x v - M v) = ⊤

namespace Pulse

variable {ε T d δ : ℝ} {S : Packets} {N n : ℕ} {u : Field}

private theorem cell_le_pulse (hN : ReadyFrom S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (hn : N ≤ n) (t : ℝ) (x v : Vel) :
    cell ε T S d n t x v ≤ pulse ε T S d N t x v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact le_trans (Finset.single_le_sum (f := fun j => cell ε T S d (N+j) t x v)
    (fun j _ => (hN.add j).cell_nonneg hε hd _ _ _ _) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    (hN.cut_le hε T hd _ t x v)

private theorem shell_lower (hN : ReadyFrom S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (hn : N ≤ n) (t : ℝ) :
    ENNReal.ofReal (velScale ε n / 2 * rho (cell ε T S d n) t 0) ≤
      peakMoment (pulse ε T S d N 0) := by
  let f := cell ε T S d n t 0
  have he (v) : 0 ≤ f v := (hN n hn).cell_nonneg hε hd _ _ _ _
  have hf : Integrable f := (hN n hn).cell_mass hε T d t 0
  have hp := half_pos (velScale_pos hε n)
  unfold rho mass
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    (hf.const_mul _) (.of_forall fun v => mul_nonneg hp.le (he v))]
  refine lintegral_mono fun v => le_iSup_of_le (freeX ε (-t) 0 v) ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← pulse_free]
  by_cases hv : cell ε T S d n t 0 v = 0
  · rw [show f v = 0 from hv,mul_zero]
    exact mul_nonneg (bracket_pos _).le (abs_nonneg _)
  exact mul_le_mul (((active_of_cell hv).speed hε).1.trans (norm_le_bracket v))
    ((cell_le_pulse hN hε hd hn t 0 v).trans (le_abs_self _)) (he v) (bracket_pos _).le


/-- The pulse data have divergent peak moment even for the bounded-density choice. -/
theorem ReadyFrom.peak (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (hd : d ≤ 1/128) :
    peakMoment (pulse ε T S d N 0) = ⊤ := by
  by_contra hfin
  obtain ⟨c,hc,hl⟩ := S.rho_cell_lower hd hε T
  have hg := (tendsto_sc (show 0 < (1+κ)+(-d) by unfold κ; linarith only [hd])).const_mul_atTop
    (show 0 < ε / 2 * c by positivity)
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_ge_atTop N).and
    (hl.and (hg.eventually (eventually_gt_atTop (peakMoment (pulse ε T S d N 0)).toReal)))).exists
  let t := T - focusWindow n
  have ht : t < T := sub_lt_self _ (sc_pos _ _)
  have hx := h₁ t ht (by unfold t; rw [sub_sub_cancel])
  have he := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (shell_lower hN hε hd hn t)
  refine h₂.not_ge (le_trans ?_ he)
  rw [← sc_mul]
  exact le_trans (by unfold velScale; ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hx (half_pos (velScale_pos hε n)).le)

/-- Simultaneous choice of a pulse with all the profile estimates and the
additional assertion about the spatial supremum. -/
theorem exists_output_peak (hε : 0 < ε) (hT : 0 < T) (hu : Profile T u) (bounded : Bool)
    (hδ : 0 < δ) : ∃ H, Output ε T u bounded δ H ∧ peakMoment (H 0) = ⊤ := by
  obtain ⟨S,hS⟩ := exists_packets Lift.approximation hT hu
  obtain ⟨N,hN,hr⟩ := ((hS.output hε hT hu bounded hδ).and S.ready_from).exists
  exact ⟨_,hN,hr.peak hε T (densityPower_upper _)⟩

end Pulse

/-- Subtracting the Maxwellian cannot restore a finite peak moment. -/
theorem heavy_of_pulse {F H : Gas} (hp : peakMoment (H 0) = ⊤)
    (hn : ∀ x v, 0 ≤ H 0 x v) (hl : ∀ x v, H 0 x v ≤ F 0 x v) :
    Heavy F := by
  let g (v : Vel) := (1 + ‖v‖) * M v
  have hm (v) : 0 ≤ g v := mul_nonneg (by positivity) (M_pos v).le
  have hc : Continuous g := (continuous_const.add continuous_norm).mul continuous_M
  have hi : Integrable g := by
    convert integrable_M.add (integrable_norm_pow_mul_M 1) using 1
    funext v
    simp [g,add_mul]
  have he : peakMoment (H 0) ≤ peakMoment (fun x v => F 0 x v - M v) +
      ENNReal.ofReal (∫ v, g v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hm)]
    unfold peakMoment
    rw [← lintegral_add_right _ hc.measurable.ennreal_ofReal]
    refine lintegral_mono fun v => iSup_le fun x => ?_
    refine le_trans (b := ENNReal.ofReal (bracket v * |F 0 x v - M v| + g v))
      (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le.trans (add_le_add_left (le_iSup
        (fun y => ENNReal.ofReal (bracket v * |F 0 y v - M v|)) x) _))
    rw [abs_of_nonneg (hn x v)]
    have hs : H 0 x v ≤ |F 0 x v - M v| + M v :=
      (hl x v).trans (sub_le_iff_le_add.mp (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left hs (bracket_pos _).le).trans (by
      rw [mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Pulse.bracket_le v) (M_pos v).le) _)
  rw [hp,top_le_iff,ENNReal.add_eq_top] at he
  exact he.resolve_right ENNReal.ofReal_ne_top

end BoltzmannBlowup.Fluid
