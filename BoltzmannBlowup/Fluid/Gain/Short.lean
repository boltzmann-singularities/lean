module

public import BoltzmannBlowup.Fluid.Gain.Weights

/-!
# Shorter time intervals and two velocity moments

Section 5, `sec:perturbation`, and the parameter choice in
`sec:conclude`. The weight `shortEnvelope` is W∗. Its sharper tail
is preserved in collisions and yields a genuine second moment. The
main estimates are `short_gain` and `short_moment`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Gain

/-- The envelope with the faster polynomial decay used before the focus. -/
def shortEnvelope (ε T t : ℝ) (x v : Vel) :=
  narrow ε T decayP t x v + bracket v ^ (-(11 : ℝ) / 2)

/-- Strict positivity of the stronger envelope. -/
theorem short_pos (ε T t : ℝ) (x v : Vel) : 0 < shortEnvelope ε T t x v :=
  add_pos (narrow_pos _ _ _ _ _ _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- The stronger envelope has measurable velocity slices. -/
theorem measurable_short (ε T t : ℝ) (x : Vel) :
    Measurable (shortEnvelope ε T t x) := by
  unfold shortEnvelope
  exact (measurable_narrow _ _ _ _ _).add (by unfold bracket; fun_prop)

/-- The stronger envelope is transported exactly. -/
theorem short_flight (ε T t s : ℝ) (x v : Vel) :
    shortEnvelope ε T s (freeX ε (s - t) x v) v = shortEnvelope ε T t x v := by
  rw [shortEnvelope, narrow_flight, shortEnvelope]

/-- The improved velocity tail can be discarded. -/
theorem short_le_envelope (ε T t : ℝ) (x v : Vel) :
    shortEnvelope ε T t x v ≤ envelope ε T t x v := by
  simp only [shortEnvelope, envelope, neg_div]
  exact add_le_add_right (decay_mono (by norm_num) v) _

/-- The polynomial tail of order eleven halves is bounded by W∗. -/
theorem power_le_short (ε T t : ℝ) (x v : Vel) :
    bracket v ^ (-(11 : ℝ) / 2) ≤ shortEnvelope ε T t x v :=
  le_add_of_nonneg_left (narrow_pos _ _ _ _ _ _).le

/-- The full gain in the short-time weight has only the polynomial tail. -/
theorem short_gain {ε T S : ℝ} (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x v,
      Bound (shortEnvelope ε T t x) (shortEnvelope ε T t x) v
        (C * bracket v ^ (-(11 : ℝ) / 2)) := by
  obtain ⟨C, hC, hc⟩ := gain_short hε hS hST
  refine ⟨2 * C, by positivity, fun t ht x v => ?_⟩
  have h := (hc t ht x v).dom zero_le_one zero_le_one
    (F := shortEnvelope ε T t x) (G := shortEnvelope ε T t x)
    (fun u => by rw [abs_of_pos (short_pos _ _ _ _ _), one_mul]; exact le_rfl)
    (fun z => by
      rw [abs_of_pos (short_pos _ _ _ _ _), one_mul]
      exact short_le_envelope _ _ _ _ _)
  exact (Bound.of_ordered h h (measurable_short _ _ _ _) (measurable_short _ _ _ _)).enlarge
    (le_of_eq (by ring))

/-- On every shorter interval W∗ has a uniformly bounded second moment.
This uses (4.2) at j = p − 2. -/
theorem short_moment {ε T S : ℝ} (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x,
      IntegralBound volume (fun v => bracket v ^ 2 * shortEnvelope ε T t x v) C := by
  obtain ⟨A, hA, ha⟩ := narrow_mass hε (hS.trans hST.le)
    (show transportB ≤ decayP - 2 by norm_num [transportB, decayP]) (by norm_num [decayP])
  obtain ⟨B, hB, hb⟩ := polynomial_mass (show (3 : ℝ) < 7 / 2 by norm_num)
  let a := -(3 - (decayP - 2)) / (1 + transportB)
  have ha' : a ≤ 0 := by norm_num [a, decayP, transportB]
  have hs := timeScale_pos hST.ne
  refine ⟨A * timeScale T S ^ a + B, by positivity, fun t ht x => ?_⟩
  have ht' : t ∈ Icc 0 (T + 1) := ⟨ht.1, by linarith [ht.2]⟩
  have hne := (ht.2.trans_lt hST).ne
  have hn := (ha t ht' hne x).enlarge (mul_le_mul
    (mul_le_of_le_one_right hA.le (decay_le_one transportB_pos.le x))
    (timeScale_short hST ht.2 ha') (Real.rpow_nonneg (timeScale_pos hne).le _) hA.le)
  refine (hn.add hb (measurable_narrow _ _ _ _ _)).mono fun v => ?_
  rw [abs_of_pos (mul_pos (pow_pos (bracket_pos _) _) (short_pos _ _ _ _ _)),
    shortEnvelope, mul_add, narrow, narrow, ← mul_assoc, ← Real.rpow_ofNat,
    ← Real.rpow_add (bracket_pos v), ← Real.rpow_add (bracket_pos v),
    show 2 + -decayP = -(decayP - 2) by ring, show (2 : ℝ) + -11 / 2 = -(7 / 2) by ring]

end BoltzmannBlowup.Fluid.Gain
