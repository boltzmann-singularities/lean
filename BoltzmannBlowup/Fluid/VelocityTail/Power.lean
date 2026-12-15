module

public import BoltzmannBlowup.Fluid.VelocityTail.Shell

/-!
# Sharp algebraic order of the incoming population

The shell estimate after `eq:data` (3.6) extends to all sufficiently high
velocities on the line Y = 0. The inner annuli overlap since the
successive speeds have ratio less than three. The outer annuli have
bounded multiplicity. Together they determine the exact velocity
power, including for the concentrating choice of the density exponent.
See `cover`, `overlap`, `cut_upper`, `pulse_upper` and `pulse_lower`.
-/

@[expose] public section
noncomputable section

open Filter Set Bornology

namespace BoltzmannBlowup.Fluid.VelocityTail

open Pulse

variable {ε T t d : ℝ} {n m N J : ℕ} {v x : Vel} {S : Packets}

/-- The physical velocity exponent corresponding to amplitude r^d on a shell. -/
def exponent (d : ℝ) : ℝ := 3 + d / (1 + κ)

/-- The exponent lies strictly between zero and four for both choices. -/
theorem exponent_range (hl : -(1:ℝ)/256 ≤ d) (hu : d ≤ 1/128) :
    0 < exponent d ∧ exponent d < 4 := by
  unfold exponent κ
  constructor <;> norm_num <;> linarith

/-- Adjacent central velocity annuli overlap. -/
theorem next_speed (hε : 0 < ε) (n : ℕ) : velScale ε (n+1) ≤ 3 * velScale ε n := by
  have h : sc 1 (1+κ) ≤ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [sc_pow]
    refine (sc_le 1 (show (1+κ) * (↑(2:ℕ):ℝ) ≤ 3 by norm_num [κ])).trans ?_
    norm_num [sc, Real.rpow_ofNat]
  rw [velScale, sc_add, ← mul_assoc, ← velScale, mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left h (velScale_pos hε n).le

/-- Every velocity above the first shell speed belongs to a central annulus. -/
theorem cover (hε : 0 < ε) (hv : velScale ε N ≤ ‖v‖) : ∃ n ≥ N, Shell ε n v := by
  have h : ∃ k, ‖v‖ < velScale ε k :=
    ((velScale_top hε).eventually (eventually_gt_atTop ‖v‖)).exists
  have hi := Nat.find_spec h
  have hN : N < Nat.find h := lt_of_not_ge fun hle => hi.not_ge ((speed_mono hε hle).trans hv)
  cases he : Nat.find h with
  | zero => omega
  | succ n =>
    rw [he] at hi
    refine ⟨n,by omega,(shell_iff hε).mpr ⟨?_,hi.le.trans (next_speed hε n)⟩⟩
    exact le_of_not_gt (Nat.find_min h (by omega))

/-- The enlarged supports at a fixed phase point meet at most three shells. -/
theorem overlap (hε : 0 < ε) (s : Finset ℕ)
    (hs : ∀ i ∈ s, Active ε T (N+i) t x v) : s.card ≤ 3 := by
  by_cases h : s.Nonempty
  · let k := s.min' h
    have hk := ((hs k (s.min'_mem h)).speed hε).2
    have he : 8 * velScale ε (N+k) < velScale ε (N+k+3) := by
      have h₃ : 8 < sc 3 (1+κ) := by
        refine (show 8 = sc 3 1 by norm_num [sc_one]).trans_lt ?_
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [κ])
      rw [velScale, velScale, sc_add (N+k) 3, ← mul_assoc ε, mul_comm (8:ℝ)]
      exact mul_lt_mul_of_pos_left h₃ (velScale_pos hε _)
    have hsub : s ⊆ Finset.Ico k (k+3) := by
      intro i hi
      refine Finset.mem_Ico.mpr ⟨s.min'_le _ hi, ?_⟩
      by_contra! hb
      have hu := he.trans_le (speed_mono hε (show N+k+3 ≤ N+i by omega))
      linarith only [hu, hk, ((hs i hi).speed hε).1]
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem scale_identity (n : ℕ) (ε d a : ℝ) (ha : 0 ≤ a) :
    (a * sc n (1+κ)) ^ exponent d * ((velScale ε n ^ 3)⁻¹ * sc n (-d)) =
      a ^ exponent d * (ε ^ 3)⁻¹ := by
  have hd : (1+κ) * exponent d = (1+κ)*3 + d := by
    rw [exponent, mul_add, mul_div_cancel₀ _ (show 1+κ ≠ 0 by norm_num [κ])]
  rw [Real.mul_rpow ha (sc_nonneg _ _), sc_rpow, hd, velScale,
    mul_pow, mul_inv_rev, sc_pow, sc_inv]
  simp only [Nat.cast_ofNat]
  calc
    _ = a ^ exponent d * (ε ^ 3)⁻¹ *
        (sc n ((1+κ)*3 + d) * sc n (-((1+κ)*3)) * sc n (-d)) := by ring
    _ = _ := by rw [sc_mul, sc_mul, show (1+κ)*3 + d + -((1+κ)*3) + -d = 0 by ring,
        sc_zero, mul_one]

/-- One active cell is bounded at the exact exponent with a constant
independent of time and position. -/
theorem cell_upper (hn : Ready S n) (hε : 0 < ε)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (T t : ℝ) (x v : Vel) :
    bracket v ^ exponent d * cell ε T S d n t x v ≤
      2 * ((1+4*ε) ^ exponent d * (ε ^ 3)⁻¹) := by
  have he := (exponent_range hl hd).1
  by_cases h : cell ε T S d n t x v = 0
  · rw [h, mul_zero]
    positivity
  have hv := (active_of_cell h).bracket_upper hε
  have hc := mul_le_mul_of_nonneg_left (hn.core_le hd (chart ε T n t x v))
    (inv_nonneg.mpr (pow_nonneg (velScale_pos hε n).le 3))
  refine (mul_le_mul (Real.rpow_le_rpow (bracket_pos v).le hv he.le) hc
    (hn.cell_nonneg hε hd T t x v) (Real.rpow_nonneg ((bracket_pos v).le.trans hv) _)).trans_eq ?_
  rw [← scale_identity n ε d (1+4*ε) (by positivity)]
  ring

/-- Bounded overlap gives the sharp velocity power for all upper cutoffs. -/
theorem cut_upper (hN : ReadyFrom S N) (hε : 0 < ε)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (J : ℕ) (T t : ℝ) (x v : Vel) :
    bracket v ^ exponent d * cut ε T S d N J t x v ≤
      6 * ((1+4*ε) ^ exponent d * (ε ^ 3)⁻¹) := by
  classical
  let A := (1+4*ε) ^ exponent d * (ε ^ 3)⁻¹
  let f (k : ℕ) := cell ε T S d (N+k) t x v
  let s := (Finset.range J).filter fun k => f k ≠ 0
  have hc : s.card ≤ 3 := overlap hε s (N := N) (T := T) (t := t) (x := x) (v := v)
    fun _ hk => active_of_cell (Finset.mem_filter.mp hk).2
  have he : (∑ k ∈ s, f k) = cut ε T S d N J t x v := Finset.sum_filter_of_ne fun _ _ h => h
  rw [← he, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul s _ (2 * A)
    (fun k _ => cell_upper (hN.add k) hε hl hd T t x v)).trans ?_
  rw [nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≤ 3 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hcard (by unfold A; positivity : 0 ≤ 2 * A)).trans_eq
    (by unfold A; ring)

/-- Global upper estimate of the infinite series at the sharp exponent. -/
theorem pulse_upper (hN : ReadyFrom S N) (hε : 0 < ε)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (T t : ℝ) (x v : Vel) :
    bracket v ^ exponent d * pulse ε T S d N t x v ≤
      6 * ((1+4*ε) ^ exponent d * (ε ^ 3)⁻¹) := by
  obtain ⟨J,hJ⟩ := (eventually_cut_velocity hε T S d N ‖v‖).exists
  rw [← hJ t x v le_rfl]
  exact cut_upper hN hε hl hd J T t x v

/-- Matching lower estimate, uniform in time and valid in every direction
once the speed is large enough. -/
theorem pulse_lower (S : Packets) (N : ℕ) (hε : 0 < ε)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∀ᶠ v in cobounded Vel, ∀ T t x, Y ε T t x v = 0 →
      (ε ^ exponent d * (ε ^ 3)⁻¹)/2 ≤
        bracket v ^ exponent d * pulse ε T S d N t x v := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (superposition_lower S hε hd)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop (velScale ε (max K N)))] with v hv T t x hY
  obtain ⟨n,hn,hs⟩ := cover hε hv
  have hp := (hK n ((le_max_left _ _).trans hn) N ((le_max_right _ _).trans hn)
    T t x v hY hs).1
  have hq := ((shell_iff hε).mp hs).1.trans (norm_le_bracket v)
  have hr := Real.rpow_le_rpow (velScale_pos hε _).le hq (exponent_range hl hd).1.le
  refine le_trans ?_ (mul_le_mul hr hp
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg (velScale_pos hε n).le _)) (half_pos (sc_pos _ _)).le)
    (Real.rpow_nonneg (bracket_pos _).le _))
  rw [← scale_identity n ε d ε hε.le]
  unfold velScale
  exact le_of_eq (by ring)

end BoltzmannBlowup.Fluid.VelocityTail
