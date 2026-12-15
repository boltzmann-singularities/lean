module

public import BoltzmannBlowup.Fluid.Mild.Pair

/-!
# Simultaneous improvement for the difference and the remainder

Section 5, `eq:control` and `eq:remainder`. Use a single-slice estimate
for the forcing to reach the stronger weight for L. The gain of decay
for its forcing then gives the sharper estimate for R directly from
the damped representation with zero data.
The main declarations are `PairBounds.remainder` and `Initial.control`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U B C D K L δ c : ℝ} {W P R F G H : Gas} {bounded : Bool}

/-- The basic weight pair with an arbitrary smaller second weight. -/
theorem KernelBounds.base_pair (h : KernelBounds ε T U C)
    (hm : ∀ t x, Measurable (P t x)) (hp : ∀ t x v, |P t x v| ≤ envelope ε T t x v) :
    PairBounds T U C (envelope ε T) P (fun _ _ v => bracket v ^ (-(9 : ℝ) / 2)) := by
  refine ⟨h.pos,measurable_envelope _ _,hm,fun _ _ _ => Real.rpow_nonneg
    (bracket_pos _).le _,power_le_envelope _ _,?_,?_⟩
  · intro t ht x v
    have hd := (h.gain t ht x v).dom (F := envelope ε T t x) (G := P t x)
      zero_le_one zero_le_one
      (fun z => by rw [abs_of_pos (Gain.envelope_pos _ _ _ _ _), one_mul])
      (fun z => by rw [one_mul]; exact hp _ _ _)
    simpa only [one_mul] using hd
  · intro t ht x v
    have hc := h.pos
    have hk := timeWeight_nonneg T t
    have hv := (Real.rpow_pos_of_pos (bracket_pos v) (-(8 : ℝ))).le
    refine ((h.density t ht x).const_mul hv).enlarge ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [neg_div] using decay_mono (by norm_num : (9 : ℝ) / 2 ≤ 8) v

/-- Gronwall multiplier for the signed difference equation. -/
def differenceMultiplier (ε T U B C K L : ℝ) :=
  2 * L * clock T (2 * (((ε ^ 2)⁻¹ * (3 * B * K + B * C)) * L)) U

/-- Positivity of the multiplier for a comparable weight. -/
theorem differenceMultiplier_pos (hL : 0 < L) (ε T U B C K : ℝ) :
    0 < differenceMultiplier ε T U B C K L :=
  mul_pos (mul_pos zero_lt_two hL) (clock_pos _ _ _)

/-- Upgrade the difference from W to any stronger admissible weight.
Here the data are measured directly in the stronger weight. -/
theorem PairBounds.upgrade (h : PairBounds T U K W P R) (k : KernelBounds ε T U C)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hw : FlightWeight ε U L W) (hp : ∀ t x v, |P t x v| ≤ envelope ε T t x v)
    (hf : Solution ε T U B F) (hg : Solution ε T U B G)
    (hfp : Control U P F B) (hgp : Control U P G B) (hr : Control U rapid G B)
    (hi : ∀ x v, |F 0 x v - G 0 x v| ≤ D * W 0 x v) :
    Control U W (F - G) (differenceMultiplier ε T U B C (K + C) L * D) := by
  have hC := k.pos
  have hK := h.pos
  let r := (ε ^ 2)⁻¹ * (3 * B * (K + C) + B * C)
  have hrate : 0 ≤ r := by unfold r; positivity
  have h₁ := h.enlarge (le_add_of_nonneg_right hC.le)
  have h₂ := (k.base_pair h.measurable_sum hp).enlarge (le_add_of_nonneg_left hK.le)
  have hv (η : ℝ) (hη : 0 < η) : Volterra ε T U D r (blend W (envelope ε T) η)
      (F - G) (signed ε F - signed ε G) := by
    refine hf.volterra_sub hg (fun x v => (hi x v).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hη.le (Gain.envelope_pos _ _ _ _ _).le)) hD
    · intro t ht x a ha hl
      exact (h₁.combine h₂ hη.le).signed_le k hB hf.weighted hg.weighted hfp hgp hr ht ha hl
  have hd := improve hT hL hD hrate (add_nonneg hB hB) hw (hf.weighted.sub hg.weighted).bound hv
  intro t ht x v
  exact (hd t ht x v).trans_eq (by unfold differenceMultiplier r; ring)

/-- The remainder gains the full decay of the forcing. -/
theorem PairBounds.remainder (h : PairBounds T U K W P R) (k : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : FlightWeight ε U L R) (hf : Positive ε T U B c G H F)
    (hg : Solution ε T U B G) (hh : Pulse.Bounds ε T δ bounded H)
    (hfp : Control U P F B) (hgp : Control U P G B) (hr : Control U rapid G B)
    (hl : Control U W (F - G) D) :
    Control U R (Mild.remainder ε T G H F) (responseConstant ε T U L (3 * B * K) * D) := by
  have hK := h.pos
  have hd := k.remainder_damped hε hB hf.toSolution hg hh
  refine hd.control k hε hT hB hf.toSolution.weighted
    (fun t ht x v => (hf.positive t ht x v).le) hf.initial.zero hw (by positivity) hD ?_
  intro s hs x v
  exact h.forcing_le hB hfp hgp hr hs hD (hl s hs.1 x) v

/-- Direct initial bound in any weight dominating the narrow profile. -/
theorem Initial.control (hi : Initial ε T G H F) (hh : Pulse.Bounds ε T δ bounded H)
    (hδ : 0 ≤ δ) (hw : ∀ x v, narrow ε T decayP 0 x v ≤ W 0 x v) :
    ∀ x v, |F 0 x v - G 0 x v| ≤ Real.exp (T / ε ^ 2) * δ * W 0 x v := by
  intro x v
  rw [hi, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (hh.nonneg _ _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hh.value _ _ _).trans
    (mul_le_mul_of_nonneg_left (hw x v) hδ)) (Real.exp_pos _).le

end BoltzmannBlowup.Fluid.Mild
