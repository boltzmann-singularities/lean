module

public import BoltzmannBlowup.Fluid.Classical.Picard
public import BoltzmannBlowup.Fluid.Gain.Short

/-!
# The stronger weight in the collision integral

Section 5 (`eq:control`). One uses the stronger envelope on the faster
input only. The weaker envelope on its partner is already available for
the damped iterates. For the differentiated products we will use the
special case with the stronger envelope on both inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Strict positivity of the stronger weight. -/
theorem weight_pos (ε T t : ℝ) (x v : Vel) : 0 < weight ε T t x v :=
  Gain.short_pos _ _ _ _ _

/-- Transport identity for the stronger weight. -/
theorem weight_flight (ε T t s : ℝ) (x v : Vel) :
    weight ε T s (freeX ε (s-t) x v) v = weight ε T t x v :=
  Gain.short_flight _ _ _ _ _ _

/-- Initial value along a free flight. -/
theorem weight_initial (ε T t : ℝ) (x v : Vel) :
    weight ε T 0 (freeX ε (-t) x v) v = weight ε T t x v := by
  simpa only [zero_sub] using weight_flight ε T t 0 x v

/-- The strong weight is bounded by the mild envelope. -/
theorem weight_le (ε T t : ℝ) (x v : Vel) :
    weight ε T t x v ≤ envelope ε T t x v := Gain.short_le_envelope _ _ _ _ _

/-- A common constant for the two collision estimates. -/
structure Estimates (ε T S C : ℝ) : Prop where
  /-- Positive constant. -/
  pos : 0 < C
  /-- Gain with the stronger weight on the faster velocity. -/
  gain : ∀ t ∈ Icc 0 S, ∀ x v, Gain.OrderedBound (weight ε T t x) (envelope ε T t x) v
    (C * timeWeight T t * weight ε T t x v)
  /-- Velocity integral of the mild envelope. -/
  mass : ∀ t ∈ Icc 0 S, ∀ x,
    Gain.IntegralBound volume (envelope ε T t x) (C * timeWeight T t)

variable {ε T S C t A B : ℝ} {x : Vel} {f : Vel → ℝ}

/-- The ordered gain and the mass bounds apply before focusing. -/
theorem estimates (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) :
    ∃ C : ℝ, Estimates ε T S C := by
  obtain ⟨A,hA,ha⟩ := Gain.gain_short hε hS hST
  obtain ⟨B,hB,hb⟩ := Gain.mass_envelope hε (hS.trans hST.le)
  refine ⟨A+B,by positivity,fun t ht x v => ?_,fun t ht x => ?_⟩
  · refine (ha t ht x v).enlarge ?_
    have hw := Gain.timeWeight_one (ht.2.trans_lt hST).ne
    exact mul_le_mul ((le_add_of_nonneg_right hB.le).trans (le_mul_of_one_le_right
      (add_nonneg hA.le hB.le) hw)) (Gain.power_le_short ε T t x v)
      (Real.rpow_nonneg (bracket_pos v).le _) (mul_nonneg (by positivity) (zero_le_one.trans hw))
  · have hn := (ht.2.trans_lt hST).ne
    have ht' : t ∈ Icc 0 (T+1) := ⟨ht.1,by linarith [ht.2]⟩
    exact (hb t ht' hn x).enlarge
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (Gain.timeWeight_nonneg _ _))

namespace Estimates

variable (h : Estimates ε T S C)
include h

/-- The absolute estimate for each pair term, with two distinct weights
for the same input. The estimate is linear in the stronger bound. -/
theorem mixed (ht : t ∈ Icc 0 S) (hf : Measurable f) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ u, |f u| ≤ A * weight ε T t x u)
    (hb : ∀ u, |f u| ≤ B * envelope ε T t x u) (v : Vel) (d : Bool) :
    Integrable (term d f v) collisionMeasure ∧
      |pair d f v| ≤ 2 * (A * B) * (C * timeWeight T t * weight ε T t x v) := by
  cases d
  · have hm := (h.mass t ht x).dom hB hb
    refine ⟨((hm.integrable hf).comp_fst scattering).const_mul (f v), ?_⟩
    rw [loss, abs_mul]
    have hw := weight_pos ε T t x v
    refine (mul_le_mul (ha v) hm.abs_le (abs_nonneg _) (by positivity)).trans ?_
    have hc := h.pos
    have hk := Gain.timeWeight_nonneg T t
    calc
      _ = 1 * (A * B) * (C * timeWeight T t * weight ε T t x v) := by ring
      _ ≤ _ := by gcongr; norm_num
  · have hg := (h.gain t ht x v).dom hA hB ha hb
    have hh := Gain.Bound.of_ordered hg hg hf hf
    exact ⟨hh.integrable hf hf,hh.abs_le.trans_eq (by ring)⟩

/-- The signed gain-minus-loss estimate. -/
theorem signed (ht : t ∈ Icc 0 S) (hf : Measurable f) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ u, |f u| ≤ A * weight ε T t x u)
    (hb : ∀ u, |f u| ≤ B * envelope ε T t x u) (v : Vel) :
    |Q f f v| ≤ 4 * (A * B) * (C * timeWeight T t * weight ε T t x v) := by
  rw [collision]
  exact (abs_sub _ _).trans ((add_le_add (h.mixed ht hf hA hB ha hb v true).2
    (h.mixed ht hf hA hB ha hb v false).2).trans_eq (by ring))

/-- Both strong weights can be used as an integrable majorant. -/
theorem strong (ht : t ∈ Icc 0 S) (x v : Vel) (d : Bool) :
    Integrable (term d (weight ε T t x) v) collisionMeasure ∧
      pair d (weight ε T t x) v ≤ 2 * (C * timeWeight T t * weight ε T t x v) := by
  obtain ⟨hi,he⟩ := h.mixed ht (f := weight ε T t x) (Gain.measurable_short _ _ _ _)
    zero_le_one zero_le_one (x := x)
    (fun u => by rw [abs_of_pos (weight_pos ..),one_mul])
    (fun u => by rw [abs_of_pos (weight_pos ..),one_mul]; exact weight_le ..) v d
  exact ⟨hi,(le_abs_self _).trans (he.trans_eq (by ring))⟩

end Estimates
end BoltzmannBlowup.Fluid.Classical
