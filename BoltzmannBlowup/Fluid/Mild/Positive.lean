module

public import BoltzmannBlowup.Fluid.Mild.Damped

/-!
# Positivity and the nonlinear equation

Section 5, `eq:datum`, `eq:split`. The positive gain of the auxiliary
equation gives the lower bound on each characteristic. Thus the
constructed solution satisfies the original nonlinear Boltzmann equation
and retains a fixed fraction of the free pulse.
The main declarations are `KernelBounds.positive` and `KernelBounds.solve`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- The compensated initial datum (5.1). -/
def Initial (ε T : ℝ) (G H F : Gas) : Prop :=
  ∀ x v, F 0 x v = G 0 x v + Real.exp (T / ε ^ 2) * H 0 x v

/-- The guaranteed positive Gaussian and pulse coefficient. -/
def survival (ε T U B C c : ℝ) : ℝ :=
  min c (Real.exp (T / ε ^ 2)) / factorLimit ε T U B C

/-- A positive coefficient gives a positive survival constant. -/
theorem survival_pos {c : ℝ} (hc : 0 < c) (ε T U B C : ℝ) :
    0 < survival ε T U B C c :=
  div_pos (lt_min hc (Real.exp_pos _)) (factorLimit_pos _ _ _ _ _)

/-- Damping can decrease the Gaussian lower coefficient, which also
allows the Gaussian to be colder after the free flight. -/
theorem survival_le {B C c : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) (ε T U : ℝ) :
    survival ε T U B C c ≤ c := by
  have he : 1 ≤ factorLimit ε T U B C := clock_one (by positivity) _ _
  exact (div_le_self (le_min hc.le (Real.exp_pos _).le) he).trans (min_le_left _ _)

/-- A mild solution with the compensated datum and quantitative lower bounds. -/
structure Positive (ε T U B c : ℝ) (G H F : Gas) : Prop
    extends Solution ε T U B F where
  /-- The exact compensated initial value. -/
  initial : Initial ε T G H F
  /-- Uniform lower bound by a Gaussian. -/
  lower : ∀ t ∈ Icc 0 U, ∀ x v, c * thermalTail c v ≤ F t x v
  /-- Strict positivity on the whole slab. -/
  positive : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v
  /-- Uniform retention and domination of the attenuated pulse. -/
  retained : ∀ t ∈ Icc 0 U, ∀ x v,
    c * H t x v ≤ pulse ε T H F t x v ∧ pulse ε T H F t x v ≤ F t x v

variable {ε T U A B C c δ : ℝ} {F G H : Gas} {bounded : Bool}

/-- Each characteristic retains at least the initial data divided by the
integrating factor. The gain is nonnegative before any sign of F is known. -/
theorem KernelBounds.initial_le (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    (hd : Flow ε T U F (modified ε F)) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    F 0 (freeX ε (-t) x v) v ≤ F t x v * factor ε F t x v := by
  let P : Gas := fun s y z => Qplus (magnitude F s y) (magnitude F s y) z
  have he : Damped ε T U F F P := by
    refine ⟨hf.joint, (h.gain_source hε hB hB hf.magnitude hf.magnitude).integrable ε, ?_⟩
    intro s hs y z
    dsimp only
    rw [mul_comm (rho F _ _)]
    exact hd s hs y z
  exact he.lower h hε hT hB hf
    (fun _ _ _ _ => integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) ht x v

/-- The auxiliary solution is positive and satisfies the signed equation. -/
theorem KernelBounds.positive (h : KernelBounds ε T U C)
    (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B) (hf : Weighted ε T U B F)
    (hd : Flow ε T U F (modified ε F)) (hi : Initial ε T G H F)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : 0 < c)
    (hg : ∀ x v, c * thermalTail c v ≤ G 0 x v) :
    Positive ε T U B (survival ε T U B C c) G H F := by
  have hM := thermalTail_pos c
  have hl (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
      c * thermalTail c v + Real.exp (T / ε ^ 2) * H t x v ≤ F t x v * factor ε F t x v := by
    have he := h.initial_le hε hT hB hf hd ht x v
    rw [hi, ← hh.free t] at he
    exact (add_le_add_left (hg _ _) _).trans he
  have hsurv (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
      survival ε T U B C c * factor ε F t x v ≤ min c (Real.exp (T / ε ^ 2)) := by
    refine (mul_le_mul_of_nonneg_left (h.factor_le hε hB hf ht x v)
      (survival_pos hc _ _ _ _ _).le).trans_eq ?_
    exact div_mul_cancel₀ _ (factorLimit_pos _ _ _ _ _).ne'
  have hb (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
      survival ε T U B C c * thermalTail (survival ε T U B C c) v ≤ F t x v := by
    apply le_of_mul_le_mul_right _ (factor_pos ε F t x v)
    rw [mul_right_comm]
    have hs := survival_pos hc ε T U B C
    have hk := thermalTail_mono hs (survival_le hB h.pos.le hc ε T U) v
    exact (mul_le_mul ((hsurv t ht x v).trans (min_le_left _ _))
      hk (thermalTail_pos _ _).le hc.le).trans ((le_add_of_nonneg_right
        (mul_nonneg (Real.exp_pos _).le (hh.nonneg t x v))).trans (hl t ht x v))
  have hp (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) : 0 < F t x v :=
    (mul_pos (survival_pos hc _ _ _ _ _) (thermalTail_pos _ v)).trans_le (hb t ht x v)
  refine ⟨h.solution hε hT hB hf ?_,hi,hb,hp,?_⟩
  · intro t ht y v
    rw [← modified_eq (fun z => (hp t ht.1 _ z).le)]
    exact hd t ht y v
  intro t ht x v
  constructor
  · apply le_of_mul_le_mul_right _ (factor_pos ε F t x v)
    rw [pulse_mul_factor, mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((hsurv t ht x v).trans (min_le_right _ _))
      (hh.nonneg t x v)
  · apply le_of_mul_le_mul_right _ (factor_pos ε F t x v)
    rw [pulse_mul_factor]
    exact (le_add_of_nonneg_left (mul_nonneg hc.le (hM v).le)).trans (hl t ht x v)

/-- Solve the actual nonlinear equation around any positive regular background
in the weighted ball. -/
theorem KernelBounds.solve (h : KernelBounds ε T U C) (hε : 0 < ε)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 ≤ A) (hg : Solution ε T U A G)
    (hp : ∀ t ∈ Icc 0 U, ∀ x v, 0 < G t x v) (hc : 0 < c)
    (hlo : ∀ x v, c * thermalTail c v ≤ G 0 x v)
    (hδ : 0 ≤ δ) (hs : δ ≤ (amplification ε T U (A + 1) C)⁻¹)
    (hh : Pulse.Bounds ε T δ bounded H) :
    ∃ F : Gas, Positive ε T U (A + 1) (survival ε T U (A + 1) C c) G H F ∧
      Control U (envelope ε T) (F - G) (amplification ε T U (A + 1) C * δ) := by
  obtain ⟨F,hf,hl,hi,hd⟩ := h.auxiliary hε hT hU hA hg hp hδ hs hh
  exact ⟨F,h.positive hε hT (by positivity) hf hd hi hh hc hlo,hl⟩

end BoltzmannBlowup.Fluid.Mild
