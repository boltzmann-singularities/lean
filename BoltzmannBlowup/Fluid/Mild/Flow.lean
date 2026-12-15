module

public import BoltzmannBlowup.Fluid.Mild.Iteration
public import BoltzmannBlowup.Fluid.Mild.Stability

/-!
# Transport equations before and after solving the fixed point

Section 5, `eq:datum`. Theorem `KernelBounds.auxiliary` gives the
untruncated transport equation with nonnegative gain. The signed
equation will follow after the lower bound has been proved.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Differentiation along all characteristics at regular times. -/
def Flow (ε T U : ℝ) (F S : Gas) : Prop :=
  ∀ t ∈ regularTimes T U, ∀ y v,
    HasDerivWithinAt (fun s => F s (freeX ε s y v) v) (S t (freeX ε t y v) v) (Icc 0 U) t

variable {ε T U A B C δ : ℝ} {F G H L S : Gas} {bounded : Bool}

/-- The transport derivative recovers the mild equation, including
at and beyond the focus. -/
theorem Flow.mild (h : Flow ε T U F S) (hT : 0 ≤ T) (hf : Joint (Icc 0 U) F)
    (hi : ∀ y v, IntegrableOn (fun s => S s (freeX ε s y v) v) (Icc 0 U)) :
    ∀ t ∈ Icc 0 U, ∀ y v, F t (freeX ε t y v) v =
      F 0 y v + ∫ s in Icc 0 t, S s (freeX ε s y v) v := by
  intro t ht y v
  simpa only [freeX_zero] using recover_integral hT (hf.line ε y v)
    (hi y v) (fun u hu => h u hu y v) t ht

/-- The derivative formulation suffices for a solution in the weighted ball. -/
theorem KernelBounds.solution (h : KernelBounds ε T U C) (hε : 0 < ε) (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hf : Weighted ε T U B F) (hd : Flow ε T U F (signed ε F)) :
    Solution ε T U B F := by
  have hi := (h.signed_source hε hB hf).integrable ε
  exact ⟨hf.joint,hf.bound,hi,hd.mild hT hf.joint hi,
    fun t ht hn => hd t ⟨ht,hn⟩⟩

/-- Extract the eighth inverse power of the velocity bracket. -/
theorem power_eight {r : ℝ} {v : Vel} (hr : bracket v ^ (8 : ℕ) * |r| ≤ A) :
    |r| ≤ A * bracket v ^ (-(8 : ℝ)) := by
  rw [Real.rpow_neg (bracket_pos v).le,
    show bracket v ^ (8 : ℝ) = bracket v ^ (8 : ℕ) from by norm_cast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos (bracket_pos _) _), mul_comm]
  exact hr

/-- The rapid bound on G implies its smallness relative to the envelope
after multiplication by a constant. -/
theorem power_eight_envelope (ε T t : ℝ) (x v : Vel) :
    bracket v ^ (-(8 : ℝ)) ≤ envelope ε T t x v := by
  refine (decay_mono (by norm_num : (9 : ℝ) / 2 ≤ 8) v).trans ?_
  simpa only [neg_div] using power_le_envelope ε T t x v

/-- Uniform bounds for the background in the rapid velocity weight and
as an exact solution in the transported weight. -/
theorem background_solutions {G : ℝ → Gas} (hε : 0 < ε) (hT : 0 ≤ T)
    (hU : U ≤ T + 1) (hg : Regular.RegularFamily ε U G) :
    ∃ A : ℝ, 0 < A ∧ ∀ a ∈ Regular.parameters ε,
      Solution ε T U A (G a) ∧
      ∀ t ∈ Icc 0 U, ∀ x v, |G a t x v| ≤ A * bracket v ^ (-(8 : ℝ)) := by
  obtain ⟨C,hc⟩ := kernel_bounds hε hT hU
  obtain ⟨A,hA,ha⟩ := hg.velocity 0 8
  refine ⟨A + 1, by positivity, fun a h => ?_⟩
  have hb : ∀ t ∈ Icc 0 U, ∀ x v, |G a t x v| ≤ (A + 1) * bracket v ^ (-(8 : ℝ)) := by
    intro t ht x v
    apply power_eight
    have hp := ha a h t ht (x,v)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hp
    exact hp.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨hc.solution hε hT (by positivity) ⟨(hg.smooth a h).continuousOn, ?_⟩
    (fun t ht => hg.flow a h t ht.1), hb⟩
  intro t ht x v
  exact (hb t ht x v).trans
    (mul_le_mul_of_nonneg_left (power_eight_envelope ε T t x v) (by positivity))

/-- The mild and differential equations for a weighted solution agree. -/
theorem Solution.derivative (h : Solution ε T U B F) : Flow ε T U F (signed ε F) :=
  fun t ht => h.flow t ht.1 ht.2

/-- A positive background solves the auxiliary equation as well. -/
theorem Solution.modified_flow (h : Solution ε T U B G)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < G t x v) : Flow ε T U G (modified ε G) := by
  intro t ht y v
  rw [modified_eq (fun z => (hp _ ht.1 _ z).le)]
  exact h.derivative t ht y v

/-- Existence of a continuous weighted solution of the untruncated
auxiliary equation. Only positivity of the background has been used. -/
theorem KernelBounds.auxiliary (h : KernelBounds ε T U C) (hε : 0 < ε)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 ≤ A) (hg : Solution ε T U A G)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < G t x v)
    (hδ : 0 ≤ δ) (hs : δ ≤ (amplification ε T U (A + 1) C)⁻¹)
    (hh : Pulse.Bounds ε T δ bounded H) :
    ∃ F : Gas, Weighted ε T U (A + 1) F ∧
      Control U (envelope ε T) (F - G) (amplification ε T U (A + 1) C * δ) ∧
      (∀ x v, F 0 x v = G 0 x v + Real.exp (T / ε ^ 2) * H 0 x v) ∧
      Flow ε T U F (modified ε F) := by
  obtain ⟨L,hl,hf,he⟩ := h.iterate hε hT hU hA hg.weighted hδ hs hh
  refine ⟨G + L,hf,?_,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact hl.bound
  · intro x v
    simp [he 0 ⟨le_rfl,hU⟩, transportIntegral]
  · intro t ht y v
    have hl' := ((h.modified_source hε (by positivity) hf).integral_flow ε ht y v).sub
      ((h.modified_source hε hA hg.weighted).integral_flow ε ht y v)
    have hd := (hg.modified_flow hp t ht y v).add
      (hl'.const_add (Real.exp (T / ε ^ 2) * H 0 y v))
    rw [add_sub_cancel] at hd
    have he' (s : ℝ) (hr : s ∈ Icc 0 U) := he s hr (freeX ε s y v) v
    apply hd.congr
    · intro s hr
      simp only [Pi.add_apply, Pi.sub_apply, he' s hr, free_line hh]
    · simp only [Pi.add_apply, Pi.sub_apply, he' t ht.1, free_line hh]

end BoltzmannBlowup.Fluid.Mild
