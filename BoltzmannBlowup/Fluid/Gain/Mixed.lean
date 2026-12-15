module

public import BoltzmannBlowup.Fluid.Gain.Plane
public import BoltzmannBlowup.Fluid.Gain.Spatial

/-!
# Combining the two mechanisms for the gain

Section 4, `eq:gain` (4.1). In `ordered_reduced`, the faster narrow
term takes advantage of localisation on the plane, while the faster
polynomial term uses the mass gain on the slower input. The theorem
`ordered_mixed` restores the spatial weight from either input.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Gain

/-- A reduced profile can be bounded by its slower polynomial decay. -/
theorem reduced_le {j h : ℝ} (hj : j ≤ h) (ε T t : ℝ) (x v : Vel) :
    reduced ε T j h t x v ≤ 2 * bracket v ^ (-j) := by
  rw [reduced, two_mul]
  exact add_le_add (loose_le _ _ _ _ _ _) (decay_mono hj _)

/-- The two possible faster inputs paired with a reduced profile on the
slower velocity. The output order is constrained by the two mechanisms
separately. -/
theorem ordered_reduced {ε T j h i l d : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hj : 1 < j) (hh : 1 < h) (hi₀ : decayQ ≤ i) (hi : i < 3) (hl : 3 < l)
    (hd : d ≤ h) (hd' : d ≤ j - (3 - i) + transportB * (1 + transportB)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      OrderedBound (reduced ε T j h t x) (reduced ε T i l t x) v
        (C * timeWeight T t * bracket v ^ (-d)) := by
  have hi' : 2 < i := lt_of_lt_of_le (by norm_num [decayQ] : 2 < decayQ) hi₀
  have ht : transportB ≤ 2 := by norm_num [transportB]
  obtain ⟨A, hA, ha⟩ := ordered_plane_weight hε hj hi' hi.ne transportB_pos.le ht
    (d := d) (by rwa [max_eq_left (sub_nonneg.mpr hi.le)])
  obtain ⟨B, hB, hb⟩ := ordered_polynomial_loose hε hT hh hi₀ hi
  obtain ⟨C, hC, hc⟩ := ordered_polynomial hh hl
  refine ⟨2 * A + (B + C), by positivity, fun t ht' hne x v => ?_⟩
  have hw := zero_lt_one.trans_le (timeWeight_one hne)
  have hv := bracket_pos v
  have h₁ := (ha hne x v).dom zero_le_one zero_le_two
    (F := loose ε T j t x) (G := reduced ε T i l t x)
    (fun u => by rw [abs_of_pos (loose_pos _ _ _ _ _ _), one_mul])
    (fun z => by
      rw [abs_of_pos (reduced_pos _ _ _ _ _ _ _)]
      exact reduced_le (hi.trans hl).le ε T t x z)
  have h₂ := (hb t ht' hne x v).add_right (hc v)
    (by unfold bracket; fun_prop) (measurable_loose _ _ _ _ _)
  refine (h₁.add_left h₂ (measurable_loose _ _ _ _ _) (measurable_reduced _ _ _ _ _ _)).enlarge ?_
  have h₃ := mul_le_mul_of_nonneg_left (decay_mono hd v) (mul_nonneg hB.le hw.le)
  have h₄ := mul_le_mul (le_mul_of_one_le_right hC.le (timeWeight_one hne)) (decay_mono hd v)
    (Real.rpow_nonneg hv.le _) (by positivity)
  change 1 * 2 * (A * timeWeight T t * bracket v ^ (-d)) + _ ≤ _
  linarith only [h₃, h₄]

/-- Ordered two-profile estimate with the sum of the spatial exponents
on the output. All constants are uniform in time on the interval with
the singular time deleted. -/
theorem ordered_mixed {ε T j h μ i l ν d : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (hj : 1 + (μ + ν) < j) (hh : 1 + (μ + ν) < h)
    (hi₀ : decayQ ≤ i) (hi : i < 3) (hl : 3 < l)
    (hd : d ≤ h) (hd' : d ≤ j - (3 - i) + transportB * (1 + transportB)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      OrderedBound (mixed ε T j h μ t x) (mixed ε T i l ν t x) v
        (C * timeWeight T t * broad d (μ + ν) x v) := by
  obtain ⟨D, hD, hD'⟩ := ordered_reduced hε hT (show 1 < j - (μ + ν) by linarith)
    (show 1 < h - (μ + ν) by linarith) hi₀ hi hl
    (sub_le_sub_right hd (μ + ν)) (by linarith)
  let L := (T + 1) / ε
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(3 + L) ^ (μ + ν) * D, by positivity, fun t ht hne x v => ?_⟩
  have hs : |(T - t) / ε| ≤ L :=
    (flight_upper hε hT ht).trans (mul_le_of_le_one_right hL.le (min_le_left _ _))
  have hC := mul_nonneg (by positivity : 0 ≤ (3 + L) ^ (μ + ν))
    (broad_pos (μ + ν) (μ + ν) x v).le
  have H : OrderedBound (mixed ε T j h μ t x) (mixed ε T i l ν t x) v
      (((3 + L) ^ (μ + ν) * broad (μ + ν) (μ + ν) x v) *
        (D * timeWeight T t * bracket v ^ (-(d - (μ + ν))))) := by
    refine IntegralBound.dom (hD' t ht hne x v) hC fun p => ?_
    unfold orderedTerm
    split
    · rename_i ho
      obtain ⟨hv, hz, _⟩ := ordered_geometry v p ho
      rw [QplusTerm, QplusTerm, abs_of_pos
        (mul_pos (mixed_pos _ _ _ _ _ _ _ _) (mixed_pos _ _ _ _ _ _ _ _))]
      exact mixed_product hμ hμ' hν hν' j h i l x v _ _ hs hv hz
    · simp
  refine H.enlarge (le_of_eq ?_)
  unfold broad
  have he : bracket v ^ (-(μ + ν)) * bracket v ^ (-(d - (μ + ν))) = bracket v ^ (-d) := by
    rw [← Real.rpow_add (bracket_pos v), show -(μ + ν) + -(d - (μ + ν)) = -d by ring]
  rw [← he]
  ring

/-- Full mixed-profile estimate. The same velocity condition works in
both speed orderings. -/
theorem mixed_gain {ε T j h μ i l ν d : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hν : 0 ≤ ν) (hν' : ν ≤ 1)
    (hj₀ : decayQ ≤ j) (hj : j < 3) (hh : 3 < h)
    (hi₀ : decayQ ≤ i) (hi : i < 3) (hl : 3 < l)
    (hs : μ + ν ≤ 1) (hd : d ≤ h) (he : d ≤ l)
    (hd' : d ≤ j + i - 3 + transportB * (1 + transportB)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 (T + 1), t ≠ T → ∀ x v,
      Bound (mixed ε T j h μ t x) (mixed ε T i l ν t x) v
        (C * timeWeight T t * broad d (μ + ν) x v) := by
  have hq : 2 < decayQ := by norm_num [decayQ]
  obtain ⟨A, hA, ha⟩ := ordered_mixed hε hT hμ hμ' hν hν'
    (show 1 + (μ + ν) < j by linarith) (by linarith : 1 + (μ + ν) < h)
    hi₀ hi hl hd (by linarith)
  obtain ⟨B, hB, hb⟩ := ordered_mixed hε hT hν hν' hμ hμ'
    (show 1 + (ν + μ) < i by linarith) (by linarith : 1 + (ν + μ) < l)
    hj₀ hj hh he (by linarith)
  refine ⟨A + B, by positivity, fun t ht hne x v => ?_⟩
  have H := Bound.of_ordered (ha t ht hne x v) (hb t ht hne x v)
    (measurable_mixed _ _ _ _ _ _ _) (measurable_mixed _ _ _ _ _ _ _)
  exact H.enlarge (le_of_eq (by rw [add_comm ν μ, add_mul, add_mul]))

end BoltzmannBlowup.Fluid.Gain
