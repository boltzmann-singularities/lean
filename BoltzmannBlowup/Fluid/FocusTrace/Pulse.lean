module

public import BoltzmannBlowup.Fluid.FocusTrace.Windows
public import BoltzmannBlowup.Fluid.Conclusion.Peak

/-!
# Two-sided time rates of the free moments

For `eq:pulse` the decisive contribution has index n with r^α comparable
to the remaining time. One shell gives the lower bound. All earlier
shells sum geometrically and only a bounded number of later ones can
contribute. The resulting estimates hold at every sufficiently late
time, with the same pulse as in `eq:free`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

open Pulse

variable {ε T t d s : ℝ} {S : Packets} {n N : ℕ}

/-- The geometric ratio of a growing moment is strictly greater than one. -/
theorem ratio_pos (hs : 0 < s) : 0 < sc 1 s - 1 := by
  rw [sub_pos,sc,pow_one]
  exact Real.one_lt_rpow (by norm_num) hs

private theorem geometric_sum (hs : 0 < s) (N J : ℕ) :
    ∑ k ∈ Finset.range J, sc (N+k) s ≤ sc (N+J) s / (sc 1 s - 1) := by
  rw [le_div_iff₀ (ratio_pos hs)]
  induction J with
  | zero =>
    rw [Finset.sum_range_zero,zero_mul]
    exact sc_nonneg _ _
  | succ J ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc N J 1, sc_add (N+J) 1]
    linarith only [ih]

private theorem window_power (n : ℕ) (s : ℝ) :
    focusWindow n ^ (-(s/α)) = sc n s := by
  rw [focusWindow,sc_rpow]
  have hα : 0 < α := zero_lt_one.trans alpha_gt_one
  congr 1
  field_simp

private theorem compare_time (hs : 0 < s) (hl : focusWindow (n+1) < T-t)
    (hu : T-t ≤ focusWindow n) :
    sc n s ≤ (T-t)^(-(s/α)) ∧ (T-t)^(-(s/α)) ≤ sc n s * sc 1 s := by
  have hn : -(s/α) ≤ 0 := neg_nonpos.mpr (div_nonneg hs.le (zero_le_one.trans alpha_gt_one.le))
  have ht : 0 < focusWindow (n+1) := sc_pos _ _
  have h₁ := Real.rpow_le_rpow_of_nonpos (ht.trans hl) hu hn
  have h₂ := Real.rpow_le_rpow_of_nonpos ht hl.le hn
  rw [window_power] at h₁
  rw [window_power,sc_add] at h₂
  exact ⟨h₁,h₂⟩

/-- Upper bound on the full moment in terms of the last shell index. -/
theorem moment_upper (hN : ReadyFrom S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (hn : N ≤ n) (ht : focusWindow (n+1) < T-t) (j : ℕ) (hs : 0 < growth d j) :
    moment j (pulse ε T S d N) t ≤
      ((4*ε)^j * unitMass * (sc 5 (growth d j) / (sc 1 (growth d j) - 1))) * sc n (growth d j) := by
  let J := n+5-N
  let s := growth d j
  have hcut : moment j (pulse ε T S d N) t =
      ∑ k ∈ Finset.range J, moment j (cell ε T S d (N+k)) t := by
    unfold moment weighted
    simp only [pulse_at_origin hε hn ht S d,cut,Finset.mul_sum]
    exact integral_finsetSum (Finset.range J)
      (f := fun k => weighted j (cell ε T S d (N+k)) t 0)
      fun k _ => cell_integrable (hN.add k) hε _ _ _ _ _
  have hC := mul_nonneg (pow_nonneg (by positivity : 0 ≤ 4*ε) j) unitMass_pos.le
  rw [hcut]
  refine (Finset.sum_le_sum fun k _ => cell_moment_upper (hN.add k) hε hd T t j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (geometric_sum hs N J) hC).trans_eq ?_
  rw [show N+J = n+5 by unfold J; omega,sc_add n 5]
  ring

/-- Two-sided growth at all sufficiently late times, for every positive
growth exponent of a natural velocity moment. -/
theorem pulse_law (hN : ReadyFrom S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (T : ℝ) (j : ℕ) (hs : 0 < growth d j) :
    Law T (growth d j / α) (moment j (pulse ε T S d N)) := by
  obtain ⟨c,hc,hc'⟩ := S.rho_cell_lower hd hε T
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc'
  let s := growth d j
  have hr := ratio_pos hs
  have h₁ := sc_pos 1 s
  have h₅ := sc_pos 5 s
  have hm := unitMass_pos
  refine ⟨div_pos hs (zero_lt_one.trans alpha_gt_one),
    (ε/2)^j * c / sc 1 s,by positivity,
    (4*ε)^j * unitMass * (sc 5 s / (sc 1 s - 1)),?_,?_⟩
  · exact mul_pos (by positivity) (div_pos h₅ hr)
  filter_upwards [window_index (max K N) T] with t h
  obtain ⟨n,hn,hl,hu⟩ := h
  have ht : t < T := sub_pos.mp ((sc_pos _ _).trans hl)
  have hNn := (le_max_right K N).trans hn
  have hKn := (le_max_left K N).trans hn
  have hx := hN n hNn
  obtain ⟨hlo,hup⟩ := compare_time hs hl hu
  constructor
  · refine (mul_le_mul_of_nonneg_left hup (by positivity :
      0 ≤ (ε/2)^j * c / sc 1 s)).trans ?_
    have he : (ε/2)^j * c / sc 1 s * (sc n s * sc 1 s) = (ε/2)^j * c * sc n s := by
      rw [mul_comm (sc n s), ← mul_assoc,div_mul_cancel₀ _ h₁.ne']
    rw [he]
    refine (cell_moment_lower hx hε hd (hK n hKn t ht hu) j).trans ?_
    exact integral_mono (cell_integrable hx hε T d t 0 j)
      (pulse_integrable hN hε d ht.le 0 (Or.inl ht.ne) j) fun v =>
        mul_le_mul_of_nonneg_left (cell_le hN hε hd hNn T t 0 v) (by positivity : 0 ≤ ‖v‖^j)
  · exact (moment_upper hN hε hd hNn hl j hs).trans
      (mul_le_mul_of_nonneg_left hlo (mul_nonneg (by positivity) (div_nonneg h₅.le hr.le)))

/-- All admissible tails of the superposition satisfy the endpoint assertions. -/
theorem observed (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    Observed T b (pulse ε T S (densityPower b) N) where
  finite _ ht x hx j _ := pulse_integrable hN hε _ ht.2 x hx j
  terminal := pulse_infinite hN hε (densityPower_upper b) T
  rates j _ := pulse_law hN hε (densityPower_upper b) T j

end BoltzmannBlowup.Fluid.FocusTrace

namespace BoltzmannBlowup.Fluid.Pulse

/-- The pulse realizing the profile has the divergent peak moment and
the additional time and trace estimates at the focusing point. -/
theorem exists_output_trace {ε T δ : ℝ} {u : Field}
    (hε : 0 < ε) (hT : 0 < T) (hu : Profile T u) (b : Bool) (hδ : 0 < δ) :
    ∃ H, Output ε T u b δ H ∧ peakMoment (H 0) = ⊤ ∧ FocusTrace.Observed T b H := by
  obtain ⟨S,hS⟩ := exists_packets Lift.approximation hT hu
  obtain ⟨N,hN,hr⟩ := ((hS.output hε hT hu b hδ).and S.ready_from).exists
  exact ⟨_,hN,hr.peak hε T (densityPower_upper _),FocusTrace.observed hr hε T b⟩

end BoltzmannBlowup.Fluid.Pulse
