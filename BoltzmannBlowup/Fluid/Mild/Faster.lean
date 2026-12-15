module

public import BoltzmannBlowup.Fluid.Mild.Existence
public import BoltzmannBlowup.Fluid.Gain.Short

/-!
# Propagation of a stronger weight on the faster input

Section 5, `eq:gain`, `eq:control`. This is used for the short-time
envelope and for polynomial bounds on the truncated solutions. Only
one input in the gain needs to be estimated in the stronger weight.
The main declarations are `Faster.propagate` and `polynomial_propagation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- An estimate in the ordering with the first input faster. -/
structure Faster (ε T U K : ℝ) (W : Gas) : Prop where
  /-- Positive constant in the ordered bound. -/
  pos : 0 < K
  /-- Pointwise nonnegativity of the weight. -/
  nonneg : ∀ t x v, 0 ≤ W t x v
  /-- Measurability of the weight in velocity. -/
  measurable : ∀ t x, Measurable (W t x)
  /-- Only the faster input receives the stronger weight. -/
  gain : ∀ t ∈ regularTimes T U, ∀ x v,
    OrderedBound (W t x) (envelope ε T t x) v (K * timeWeight T t * W t x v)

variable {ε T U A B C K : ℝ} {W F : Gas}

/-- Restricting the envelope estimate to the ordered region. -/
theorem KernelBounds.faster (h : KernelBounds ε T U C) :
    Faster ε T U C (envelope ε T) := by
  refine ⟨h.pos,fun _ _ _ => (Gain.envelope_pos _ _ _ _ _).le,measurable_envelope _ _,?_⟩
  intro t ht x v
  have hc := h.pos
  have hk := timeWeight_nonneg T t
  have hm := (h.gain t ht x v).enlarge (mul_le_mul_of_nonneg_left
    (power_le_envelope ε T t x v) (by positivity))
  refine IntegralBound.mono_ae hm (ae_of_all _ fun p => ?_)
  unfold orderedTerm
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

/-- Adding a multiple of the basic envelope to an ordered weight has
a cost independent of the multiple. -/
theorem Faster.combine (h : Faster ε T U K W) (k : KernelBounds ε T U C)
    {η : ℝ} (hη : 0 ≤ η) : Faster ε T U (K + C) (blend W (envelope ε T) η) := by
  have hc := k.pos
  have hk := h.pos
  refine ⟨by positivity,fun _ _ _ => add_nonneg (h.nonneg _ _ _)
    (mul_nonneg hη (Gain.envelope_pos _ _ _ _ _).le),
    fun _ _ => (h.measurable _ _).add ((measurable_envelope _ _ _ _).const_mul η),?_⟩
  intro t ht x v
  have hu := IntegralBound.const_mul (k.faster.gain t ht x v) hη
  refine IntegralBound.enlarge (IntegralBound.add_of_le (h.gain t ht x v) hu
    (measurable_ordered (h.measurable t x) (measurable_envelope _ _ _ _) v) ?_) ?_
  · intro p
    unfold orderedTerm
    split
    · simp only [QplusTerm, blend, add_mul, mul_assoc]
      exact abs_add_le _ _
    · simp
  · have hW := h.nonneg t x v
    have he := Gain.envelope_pos ε T t x v
    have ht' := timeWeight_nonneg T t
    unfold blend
    linarith only [show 0 ≤ C * timeWeight T t * W t x v by positivity,
      show 0 ≤ K * timeWeight T t * η * envelope ε T t x v by positivity]

/-- The ordered estimate and the original mass bound control the true
collision source in the stronger weight. -/
theorem Faster.signed_le (h : Faster ε T U K W) (k : KernelBounds ε T U C)
    (hB : 0 ≤ B) (hf : Weighted ε T U B F) {t : ℝ} (ht : t ∈ regularTimes T U)
    {x : Vel} {a : ℝ} (ha : 0 ≤ a) (hw : ∀ z, |F t x z| ≤ a * W t x z) (v : Vel) :
    |signed ε F t x v| ≤
      ((ε ^ 2)⁻¹ * (2 * B * K + B * C)) * a * timeWeight T t * W t x v := by
  have hp := (h.gain t ht x v).dom ha hB hw (hf.bound t ht.1 x)
  have hm := hf.joint.measurable ht.1 x
  have hg := (Bound.of_ordered hp hp hm hm).abs_le
  have hr : |rho F t x| ≤ B * (C * timeWeight T t) := (k.number hB hf ht x).abs_le
  have hd := mul_le_mul (hw v) hr (abs_nonneg _) ((abs_nonneg _).trans (hw v))
  rw [← abs_mul] at hd
  rw [signed_eq, collision, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hg hd))
    (by positivity)).trans_eq (by ring)

/-- Stronger weight propagation under the faster-input bound, uniform
over solutions with a common envelope bound and a prescribed initial norm. -/
theorem Faster.propagate (h : Faster ε T U K W) (k : KernelBounds ε T U C)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hw : FlightWeight ε U 1 W) :
    ∃ D : ℝ, 0 < D ∧ ∀ {A : ℝ} {F : Gas}, 0 ≤ A → Solution ε T U B F →
      (∀ x v, |F 0 x v| ≤ A * W 0 x v) → Control U W F (D * A) := by
  have hK := h.pos
  have hC := k.pos
  let r := (ε ^ 2)⁻¹ * (2 * B * (K + C) + B * C)
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨2 * clock T (2 * (r * 1)) U, mul_pos zero_lt_two (clock_pos _ _ _),?_⟩
  intro A F hA hf hi
  have hv (η : ℝ) (hη : 0 < η) :
      Volterra ε T U A r (blend W (envelope ε T) η) F (signed ε F) := by
    refine ⟨hf.integrable,hf.mild,fun x v => (hi x v).trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg hη.le (Gain.envelope_pos _ _ _ _ _).le)) hA
    · intro t ht x a ha hu
      exact (h.combine k hη.le).signed_le k hB hf.weighted ht ha hu
  have hd := improve hT le_rfl hA hr hB hw hf.bound hv
  intro t ht x v
  exact (hd t ht x v).trans_eq (by ring)

/-- Any polynomial bound initially present with exponent above one
propagates on the slab, without worsening the exponent. -/
theorem polynomial_propagation {m : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (hm : 1 < m) :
    ∃ D : ℝ, 0 < D ∧ ∀ {A : ℝ} {F : Gas}, 0 ≤ A → Solution ε T U B F →
      (∀ x v, |F 0 x v| ≤ A * bracket v ^ (-m)) →
      ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * A * bracket v ^ (-m) := by
  obtain ⟨K,hK,hk⟩ := ordered_polynomial_envelope hε hT hm
  obtain ⟨C,k⟩ := kernel_bounds hε hT hU
  have h : Faster ε T U K (fun _ _ v => bracket v ^ (-m)) := by
    refine ⟨hK,fun _ _ _ => Real.rpow_nonneg (bracket_pos _).le _,?_,
      fun t ht => hk t (Icc_subset_Icc le_rfl hU ht.1) ht.2⟩
    intro t x
    unfold bracket
    fun_prop
  exact h.propagate k hT hB (flight_velocity _ _ _ (fun _ => Real.rpow_nonneg (bracket_pos _).le _))

end BoltzmannBlowup.Fluid.Mild
