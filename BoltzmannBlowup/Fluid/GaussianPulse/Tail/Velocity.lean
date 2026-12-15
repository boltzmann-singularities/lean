module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Annulus

/-!
# The exact velocity exponent and shell geometry

For the parameters of `eq:pulse`, the ratio of successive physical
velocity scales lies strictly between two and three. The inner annuli
cover the tail in every direction. The enlarged supports have
multiplicity at most three.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {S : Packets} {N n : ℕ} {ε T d t : ℝ} {x v : Vel}

/-- The velocity exponent in the bound after (3.6), including its endpoint. -/
def order (d : ℝ) := 3 + d / (1 + speedPower)

/-- The exact exponents in the bounded and concentrating branches. -/
theorem order_eq (b : Bool) :
    order (exponent b) = if b then 3+(1:ℝ)/130 else 3-(1:ℝ)/260 := by
  cases b <;> norm_num [order,exponent,speedPower]

/-- Both algebraic exponents are positive and strictly less than four. -/
theorem order_range (hl : -(1:ℝ)/256 ≤ d) (hu : d ≤ 1/128) :
    0 < order d ∧ order d < 4 := by
  unfold order speedPower
  constructor <;> norm_num <;> linarith

/-- The velocity sequence is increasing. -/
theorem velocity_mono (hε : 0 < ε) : Monotone (velocity ε) := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [velocity,velocity,sc_add]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (sc_nonneg _ _) (one_le_sc _ (by norm_num [speedPower]))) hε.le

/-- Adjacent annuli overlap even at the larger speed exponent 1/64. -/
theorem next_velocity (hε : 0 < ε) (n : ℕ) : velocity ε (n+1) ≤ 3 * velocity ε n := by
  have h : sc 1 (1+speedPower) ≤ 3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [sc_pow]
    refine (sc_le 1 (show (1+speedPower) * (↑(2:ℕ):ℝ) ≤ 3 by norm_num [speedPower])).trans ?_
    norm_num [sc,Real.rpow_ofNat]
  rw [velocity,sc_add,← mul_assoc,← velocity,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left h (velocity_pos hε n).le

/-- Every speed at least the first scale lies in a plateau of the tail. -/
theorem cover (hε : 0 < ε) (hv : velocity ε N ≤ ‖v‖) : ∃ n ≥ N, Annulus ε n v := by
  have h : ∃ k, ‖v‖ < velocity ε k :=
    ((velocity_top hε).eventually (eventually_gt_atTop ‖v‖)).exists
  have hi := Nat.find_spec h
  have hN : N < Nat.find h := lt_of_not_ge fun hle => hi.not_ge ((velocity_mono hε hle).trans hv)
  cases he : Nat.find h with
  | zero => omega
  | succ n =>
    rw [he] at hi
    refine ⟨n,by omega,(annulus_iff hε).mpr ⟨?_,hi.le.trans (next_velocity hε n)⟩⟩
    exact le_of_not_gt (Nat.find_min h (by omega))

/-- There are at most three nonzero summands at any fixed velocity. -/
theorem overlap (hε : 0 < ε) (s : Finset ℕ)
    (hs : ∀ i ∈ s, velocity ε (N+i) / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * velocity ε (N+i)) :
    s.card ≤ 3 := by
  by_cases h : s.Nonempty
  · let k := s.min' h
    have hk := (hs k (s.min'_mem h)).2
    have he : 8 * velocity ε (N+k) < velocity ε (N+k+3) := by
      have h₃ : 8 < sc 3 (1+speedPower) := by
        refine (show 8 = sc 3 1 by norm_num [sc_one]).trans_lt ?_
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [speedPower])
      rw [velocity,velocity,sc_add (N+k) 3,← mul_assoc ε,mul_comm (8:ℝ)]
      exact mul_lt_mul_of_pos_left h₃ (velocity_pos hε _)
    have hsub : s ⊆ Finset.Ico k (k+3) := by
      intro i hi
      refine Finset.mem_Ico.mpr ⟨s.min'_le _ hi,?_⟩
      by_contra! hb
      have hu := he.trans_le (velocity_mono hε (show N+k+3 ≤ N+i by omega))
      linarith only [hu,hk,(hs i hi).1]
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- At the exact weight the shell index cancels from the magnitude. -/
theorem scale_identity (n : ℕ) (ε d a : ℝ) (ha : 0 ≤ a) :
    (a * sc n (1+speedPower)) ^ order d * ((velocity ε n ^ 3)⁻¹ * sc n (-d)) =
      a ^ order d * (ε ^ 3)⁻¹ := by
  have hd : (1+speedPower) * order d = (1+speedPower)*3 + d := by
    rw [order,mul_add,mul_div_cancel₀ _ (show 1+speedPower ≠ 0 by norm_num [speedPower])]
  rw [Real.mul_rpow ha (sc_nonneg _ _),sc_rpow,hd,velocity,mul_pow,mul_inv_rev,sc_pow,sc_inv]
  simp only [Nat.cast_ofNat]
  calc
    _ = a ^ order d * (ε ^ 3)⁻¹ *
        (sc n ((1+speedPower)*3 + d) * sc n (-((1+speedPower)*3)) * sc n (-d)) := by ring
    _ = _ := by rw [sc_mul,sc_mul,
        show (1+speedPower)*3 + d + -((1+speedPower)*3) + -d = 0 by ring,sc_zero,mul_one]

/-- Uniform lower bound at every sufficiently high velocity on the incoming line. -/
theorem Controls.weighted_lower (hN : Controls S d N) (hε : 0 < ε)
    (hd : 0 < order d) (hY : Y ε T t x v = 0) (hv : velocity ε N ≤ ‖v‖) :
    ε ^ order d * (ε ^ 3)⁻¹ / 2 ≤ bracket v ^ order d * series ε T S d N t x v := by
  obtain ⟨n,hn,hs⟩ := cover hε hv
  have hp := (hN.lower hε hn hY hs).trans (hN.include_shell hε hn T t x v).1
  have hq := ((annulus_iff hε).mp hs).1.trans (norm_le_bracket v)
  have hr := Real.rpow_le_rpow (velocity_pos hε _).le hq hd.le
  have hK := velocity_pos hε n
  have hD := sc_pos n (-d)
  refine le_trans ?_ (mul_le_mul hr hp (by positivity) (Real.rpow_nonneg (bracket_pos _).le _))
  rw [← scale_identity n ε d ε hε.le,mul_div_assoc]
  rfl

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
