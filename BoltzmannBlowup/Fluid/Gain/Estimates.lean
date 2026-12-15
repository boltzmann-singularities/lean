module

public import BoltzmannBlowup.Fluid.Gain.Mixed

/-!
# The four gain estimates

Section 4, `eq:gain` (4.1). Theorems `gain_spatial`, `gain_derivative`,
`gain_envelope`, and `gain_short` are the four estimates in order. Each
is an absolute integral estimate, so it also proves integrability. The
first three hold on the slightly extended time interval with the focus
removed, as needed for the second family of solutions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Gain

/-- First estimate in (4.1), preserving the spatial weight of the remainder. -/
theorem gain_spatial {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      Bound (fun u => narrow ε T decayP t x u + broad (9 / 2) transportB x u)
        (envelope ε T t x) v (C * timeWeight T t * broad (9 / 2) transportB x v) := by
  have h := mixed_gain (j := decayP) (i := decayP) (h := 9 / 2) (l := 9 / 2)
    (μ := transportB) (ν := 0) (d := 9 / 2) hε hT transportB_pos.le transportB_lt_one.le
    le_rfl zero_le_one (by norm_num [decayQ, decayP]) (by norm_num [decayP]) (by norm_num)
    (by norm_num [decayQ, decayP]) (by norm_num [decayP]) (by norm_num)
    (by norm_num [transportB]) le_rfl le_rfl (by norm_num [decayP, transportB])
  simp only [mixed_eq_envelope, add_zero] at h
  exact h

/-- Second estimate in (4.1), for the first spatial derivative. -/
theorem gain_derivative {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      Bound (fun u => narrow ε T decayQ t x u + bracket u ^ (-(7 : ℝ) / 2))
        (envelope ε T t x) v (C * timeWeight T t * bracket v ^ (-(7 : ℝ) / 2)) := by
  have h := mixed_gain (j := decayQ) (i := decayP) (h := 7 / 2) (l := 9 / 2)
    (μ := 0) (ν := 0) (d := 7 / 2) hε hT le_rfl zero_le_one le_rfl zero_le_one
    le_rfl (by norm_num [decayQ]) (by norm_num) (by norm_num [decayQ, decayP])
    (by norm_num [decayP]) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num [decayP, decayQ, transportB])
  simp only [mixed_eq_envelope, add_zero] at h
  unfold mixed at h
  simpa only [broad, neg_zero, Real.rpow_zero, mul_one, neg_div] using h

/-- Third estimate in (4.1), uniform in space on the transported envelope. -/
theorem gain_envelope {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      Bound (envelope ε T t x) (envelope ε T t x) v
        (C * timeWeight T t * bracket v ^ (-(9 : ℝ) / 2)) := by
  have h := mixed_gain (j := decayP) (i := decayP) (h := 9 / 2) (l := 9 / 2)
    (μ := 0) (ν := 0) (d := 9 / 2) hε hT le_rfl zero_le_one le_rfl zero_le_one
    (by norm_num [decayQ, decayP]) (by norm_num [decayP]) (by norm_num)
    (by norm_num [decayQ, decayP]) (by norm_num [decayP]) (by norm_num) (by norm_num)
    le_rfl le_rfl (by norm_num [decayP, transportB])
  simpa only [mixed_eq_envelope, add_zero, broad, neg_zero, Real.rpow_zero, mul_one, neg_div]
    using h

/-- Polynomial domination of the transported envelope. -/
theorem envelope_le (ε T t : ℝ) (x z : Vel) :
    envelope ε T t x z ≤ 2 * bracket z ^ (-decayP) := by
  rw [envelope, two_mul, neg_div]
  exact add_le_add (narrow_le _ _ _ _ _ _) (decay_mono (by norm_num [decayP]) z)

/-- Negative powers of the truncated time distance are bounded on every
interval ending before the focus. -/
theorem timeScale_short {S T t α : ℝ} (hST : S < T) (ht : t ≤ S) (hα : α ≤ 0) :
    timeScale T t ^ α ≤ timeScale T S ^ α := by
  apply Real.rpow_le_rpow_of_nonpos (timeScale_pos hST.ne) _ hα
  exact min_le_min_left _ (by rw [abs_of_pos (sub_pos.mpr hST),
    abs_of_pos (sub_pos.mpr (ht.trans_lt hST))]; linarith)

/-- Fourth estimate in (4.1), on a shorter interval with a higher
polynomial weight placed on the faster velocity. -/
theorem gain_short {ε T S : ℝ} (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ x v,
      OrderedBound (fun u => narrow ε T decayP t x u + bracket u ^ (-(11 : ℝ) / 2))
        (envelope ε T t x) v (C * bracket v ^ (-(11 : ℝ) / 2)) := by
  have hT := hS.trans hST.le
  have hτ := timeScale_pos hST.ne
  obtain ⟨A, hA, ha⟩ := ordered_plane_weight (m := decayP) (j := decayP) (α := 2)
    (d := 11 / 2) hε (by norm_num [decayP]) (by norm_num [decayP]) (by norm_num [decayP])
    zero_le_two le_rfl (by norm_num [decayP, transportB])
  obtain ⟨B, hB, hb⟩ := ordered_polynomial_envelope hε hT (show (1 : ℝ) < 11 / 2 by norm_num)
  refine ⟨2 * A * timeScale T S ^ (-(2 : ℝ)) + B * timeWeight T S,
    by unfold timeWeight; positivity, fun t ht x v => ?_⟩
  have hne := (ht.2.trans_lt hST).ne
  have ht' : t ∈ Icc 0 (T + 1) := ⟨ht.1, by linarith [ht.2]⟩
  have h := (ha hne x v).dom zero_le_one zero_le_two
    (F := narrow ε T decayP t x) (G := envelope ε T t x)
    (fun u => by
      rw [abs_of_pos (narrow_pos _ _ _ _ _ _), one_mul]
      exact narrow_le_loose _ _ _ _ _ _)
    (fun z => by rw [abs_of_pos (envelope_pos _ _ _ _ _)]; exact envelope_le _ _ _ _ _)
  simp only [neg_div]
  refine (h.add_left (hb t ht' hne x v) (measurable_narrow _ _ _ _ _)
    (measurable_envelope _ _ _ _)).enlarge ?_
  have hv := bracket_pos v
  rw [one_mul, add_mul, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (timeScale_short hST ht.2 (by norm_num)) (by positivity))
      (by positivity)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (timeScale_short hST ht.2 (neg_nonpos.mpr transportB_pos.le))
          hB.le) (by positivity))

end BoltzmannBlowup.Fluid.Gain
