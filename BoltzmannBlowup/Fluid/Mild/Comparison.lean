module

public import BoltzmannBlowup.Fluid.Mild.Split

/-!
# Improving the weight in an integral equation

Sections 5 and 6, `eq:control`, `eq:remainder`. One may add a small
multiple of the original envelope to the desired weight, obtain a
uniform estimate for the enlarged weight by Gronwall, and then let
the multiple tend to zero. The initial bound in the enlarged weight
can diverge with the parameter.
The main declaration is `improve`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- A weight with a small copy of a second weight added. -/
def blend (W P : Gas) (η : ℝ) : Gas := fun t x v => W t x v + η * P t x v

/-- Comparison by a nonnegative weight is stable under larger constants. -/
theorem Control.enlarge {U A B : ℝ} {W F : Gas} (h : Control U W F A)
    (hw : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ W t x v) (hAB : A ≤ B) : Control U W F B :=
  fun t ht x v => (h t ht x v).trans (mul_le_mul_of_nonneg_right hAB (hw t ht x v))

/-- The constant in the characteristic comparison can be increased. -/
theorem FlightWeight.enlarge {ε U L M : ℝ} {W : Gas}
    (h : FlightWeight ε U L W) (hL : L ≤ M) : FlightWeight ε U M W :=
  ⟨h.const_pos.trans_le hL,h.nonneg,fun t ht s hs x v => (h.compare t ht s hs x v).trans
    (mul_le_mul_of_nonneg_right hL (h.nonneg t ht x v))⟩

/-- Sums of comparable weights are comparable with the same constant. -/
theorem FlightWeight.add {ε U L : ℝ} {W P : Gas}
    (h : FlightWeight ε U L W) (g : FlightWeight ε U L P) :
    FlightWeight ε U L (W + P) := by
  refine ⟨h.const_pos,fun t ht x v => add_nonneg (h.nonneg t ht x v) (g.nonneg t ht x v),?_⟩
  intro t ht s hs x v
  simp only [Pi.add_apply, mul_add]
  exact add_le_add (h.compare t ht s hs x v) (g.compare t ht s hs x v)

/-- Nonnegative scalar multiples preserve the comparison constant. -/
theorem FlightWeight.const_mul {ε U L η : ℝ} {W : Gas}
    (h : FlightWeight ε U L W) (hη : 0 ≤ η) :
    FlightWeight ε U L (fun t x v => η * W t x v) := by
  refine ⟨h.const_pos,fun t ht x v => mul_nonneg hη (h.nonneg t ht x v),?_⟩
  intro t ht s hs x v
  exact (mul_le_mul_of_nonneg_left (h.compare t ht s hs x v) hη).trans_eq
    (mul_left_comm _ _ _)

/-- Adding an envelope leaves the comparison constant unchanged when
that constant dominates one. -/
theorem FlightWeight.blend_envelope {ε T U L η : ℝ} {W : Gas}
    (h : FlightWeight ε U L W) (hL : 1 ≤ L) (hη : 0 ≤ η) :
    FlightWeight ε U L (blend W (envelope ε T) η) :=
  h.add (((envelope_flightWeight _ _ _).enlarge hL).const_mul hη)

/-- A weight independent of position and time is constant along a flight. -/
theorem flight_velocity (ε U : ℝ) (w : Vel → ℝ) (hw : ∀ v, 0 ≤ w v) :
    FlightWeight ε U 1 (fun _ _ v => w v) :=
  ⟨zero_lt_one,fun _ _ _ v => hw v,fun _ _ _ _ _ _ => (one_mul _).ge⟩

/-- The narrow weights are transported exactly. -/
theorem flight_narrow (ε T U j : ℝ) : FlightWeight ε U 1 (narrow ε T j) := by
  refine ⟨zero_lt_one,fun _ _ _ _ => (narrow_pos _ _ _ _ _ _).le,?_⟩
  intro t ht s hs x v
  rw [narrow_flight, one_mul]

/-- A uniform comparison for the spatial weights on the closed slab. -/
theorem flight_broad {ε U μ : ℝ} (hε : 0 < ε) (hU : 0 ≤ U) (hμ : 0 ≤ μ) (m : ℝ) :
    FlightWeight ε U ((1 + U / ε) ^ μ) (fun _ => broad m μ) := by
  refine ⟨by positivity,fun _ _ _ _ => (broad_pos _ _ _ _).le,?_⟩
  intro t ht s hs x v
  refine broad_flight hμ ?_ m x v
  rw [abs_div, abs_of_pos hε, abs_of_nonpos (sub_nonpos.mpr hs.2)]
  exact div_le_div_of_nonneg_right (by linarith only [hs.1,ht.2]) hε.le

/-- Uniform comparison in a family of enlarged weights passes to the
weight with the envelope removed. -/
theorem control_limit {U B : ℝ} {F W P : Gas}
    (h : ∀ η : ℝ, 0 < η → Control U (blend W P η) F B) : Control U W F B := by
  intro t ht x v
  have hn : Tendsto (fun η : ℝ => B * blend W P η t x v) (𝓝[>] 0)
      (𝓝 (B * W t x v)) := by
    have ht0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [blend, zero_mul, add_zero] using
      ((ht0.mul_const (P t x v)).const_add (W t x v)).const_mul B
  refine ge_of_tendsto hn ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact h η hη t ht x v

/-- Bound in a larger weight implies a finite preliminary estimate for
each positive enlargement parameter. -/
theorem Control.finite_blend {U B η : ℝ} {F W P : Gas} (h : Control U P F B)
    (hw : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ W t x v) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ Control U (blend W P η) F D := by
  refine ⟨B / η,by positivity,fun t ht x v => (h t ht x v).trans ?_⟩
  have he : B * P t x v = B / η * (η * P t x v) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hη.ne']
  exact he.le.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hw t ht x v)) (by positivity))

/-- Uniform weight improvement for an integral equation, based solely on
the initial data and the single-slice estimates. -/
theorem improve {ε T U L A K B : ℝ} {W F S : Gas}
    (hT : 0 ≤ T) (hL : 1 ≤ L) (hA : 0 ≤ A) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hw : FlightWeight ε U L W) (hb : Control U (envelope ε T) F B)
    (hv : ∀ η : ℝ, 0 < η → Volterra ε T U A K (blend W (envelope ε T) η) F S) :
    Control U W F (2 * (L * A) * clock T (2 * (K * L)) U) :=
  control_limit (P := envelope ε T) (fun η hη => volterra_bound hT hK hA
    (hw.blend_envelope hL hη.le) (hv η hη) (hb.finite_blend hw.nonneg hB hη))

end BoltzmannBlowup.Fluid.Mild
