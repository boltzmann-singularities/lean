module

public import BoltzmannBlowup.Fluid.Mild.Clock
public import BoltzmannBlowup.Fluid.Gain.Weights

/-!
# Continuity and evaluation on free trajectories

Section 5, `sec:perturbation`. The characteristic integral `transportIntegral`
acts on sources continuous away from the focusing slice, with a uniform
integrable time majorant. Theorem `Source.integral_joint` gives continuity
all the way through that slice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- Joint continuity in the time variable restricted to S and all phase variables. -/
def Joint (S : Set ℝ) (F : Gas) : Prop :=
  ContinuousOn (fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) (S ×ˢ univ)

/-- Uniform absolute bound on a closed time slab in a given weight. -/
def Control (U : ℝ) (W F : Gas) (B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ B * W t x v

/-- Continuous functions in the weighted ball used for the nonlinear map. -/
structure Weighted (ε T U B : ℝ) (F : Gas) : Prop where
  /-- Joint continuity on the closed time slab. -/
  joint : Joint (Icc 0 U) F
  /-- The pointwise velocity weight. -/
  bound : Control U (envelope ε T) F B

/-- A source regular off the focus with a uniform time majorant. -/
structure Source (T U : ℝ) (S : Gas) : Prop where
  /-- Joint continuity away from the focusing time. -/
  joint : Joint (regularTimes T U) S
  /-- Uniform control by the time weight. -/
  bounded : ∃ C : ℝ, ∀ s ∈ regularTimes T U, ∀ x v, |S s x v| ≤ C * timeWeight T s

/-- Integral of a source from time zero to the point on the trajectory. -/
def transportIntegral (ε : ℝ) (S : Gas) : Gas := fun t x v =>
  ∫ s in Icc 0 t, S s (freeX ε (s - t) x v) v

/-- The transported integral of the density is precisely the attenuation action. -/
theorem action_eq_transportIntegral (ε : ℝ) (F : Gas) :
    action ε F = transportIntegral ε (fun t x _ => rho F t x) := rfl

/-- The free displacement at time zero vanishes. -/
theorem freeX_zero (ε : ℝ) (x v : Vel) : freeX ε 0 x v = x := by simp [freeX]

/-- Composition of free flights. -/
theorem freeX_add (ε t s : ℝ) (x v : Vel) :
    freeX ε s (freeX ε t x v) v = freeX ε (s + t) x v := by
  unfold freeX
  rw [add_assoc, ← add_smul, ← add_div, add_comm t s]

/-- Free displacement along a trajectory. -/
theorem freeX_line (ε t s : ℝ) (y v : Vel) :
    freeX ε (s - t) (freeX ε t y v) v = freeX ε s y v := by
  rw [freeX_add, sub_add_cancel]

/-- Use the initial position as the trajectory coordinate. -/
theorem transportIntegral_line (ε : ℝ) (S : Gas) (t : ℝ) (y v : Vel) :
    transportIntegral ε S t (freeX ε t y v) v =
      ∫ s in Icc 0 t, S s (freeX ε s y v) v := by
  simp only [transportIntegral, freeX_line]

/-- The action along the trajectory is an ordinary primitive. -/
theorem action_line (ε : ℝ) (F : Gas) (t : ℝ) (y v : Vel) :
    action ε F t (freeX ε t y v) v =
      ∫ s in Icc 0 t, rho F s (freeX ε s y v) := by
  simp only [action, freeX_line]

variable {T U ε B : ℝ} {F G : Gas}

/-- A mild solution lies in the continuous weighted ball. -/
theorem Solution.weighted (h : Solution ε T U B F) : Weighted ε T U B F :=
  ⟨h.continuous, h.bound⟩

/-- Restrict joint continuity to a smaller time set. -/
theorem Joint.mono {S R : Set ℝ} (h : Joint S F) (hs : R ⊆ S) : Joint R F :=
  ContinuousOn.mono h (fun _ hp => ⟨hs hp.1, hp.2⟩)

/-- Sums preserve joint continuity. -/
theorem Joint.add {S : Set ℝ} (hf : Joint S F) (hg : Joint S G) : Joint S (F + G) :=
  ContinuousOn.add hf hg

/-- Differences preserve joint continuity. -/
theorem Joint.sub {S : Set ℝ} (hf : Joint S F) (hg : Joint S G) : Joint S (F - G) :=
  ContinuousOn.sub hf hg

/-- Restriction of a jointly continuous gas to one phase slice. -/
theorem Joint.phase {S : Set ℝ} (h : Joint S F) {t : ℝ} (ht : t ∈ S) :
    Continuous (Function.uncurry (F t)) :=
  ContinuousOn.comp_continuous h (f := fun p => (t,p)) (by fun_prop) (fun _ => ⟨ht,trivial⟩)

/-- Measurability in the velocity variable. -/
theorem Joint.measurable {S : Set ℝ} (h : Joint S F) {t : ℝ} (ht : t ∈ S) (x : Vel) :
    Measurable (F t x) :=
  (h.phase ht).measurable.comp (show Measurable (fun v : Vel => (x,v)) by fun_prop)

/-- Joint continuity on a time set implies continuity along each free line. -/
theorem Joint.line {S : Set ℝ} (h : Joint S F) (ε : ℝ) (y v : Vel) :
    ContinuousOn (fun s => F s (freeX ε s y v) v) S :=
  ContinuousOn.comp h (f := fun s => (s, freeX ε s y v, v)) (by unfold freeX; fun_prop)
    (fun _ hs => ⟨hs,trivial⟩)

/-- Integrability of a bounded source along every free trajectory. -/
theorem Source.integrable (h : Source T U F) (ε : ℝ) (y v : Vel) :
    IntegrableOn (fun s => F s (freeX ε s y v) v) (Icc 0 U) := by
  obtain ⟨C,hC⟩ := h.bounded
  exact integrable_regular (h.joint.line ε y v) ((integrableOn_timeWeight T 0 U).const_mul C)
    (fun s hs => hC s hs _ _)

/-- Continuity of the transported integral, also at the exceptional time. -/
theorem Source.integral_joint (h : Source T U F) (ε : ℝ) :
    Joint (Icc 0 U) (transportIntegral ε F) := by
  obtain ⟨C, hC⟩ := h.bounded
  let f := fun (p : ℝ × Phase) (s : ℝ) => F s (freeX ε (s - p.1) p.2.1 p.2.2) p.2.2
  have hc : ContinuousOn (Function.uncurry f) ((Icc 0 U ×ˢ univ) ×ˢ regularTimes T U) :=
    ContinuousOn.comp h.joint (f := fun q : (ℝ × Phase) × ℝ =>
      (q.2,freeX ε (q.2 - q.1.1) q.1.2.1 q.1.2.2,q.1.2.2))
        (by unfold freeX; fun_prop) (fun _ hq => ⟨hq.2,trivial⟩)
  exact continuousOn_primitive (τ := Prod.fst) (by fun_prop) (fun _ hp => hp.1)
    hc ((integrableOn_timeWeight T 0 U).const_mul C) (fun _ _ s hs => hC s hs _ _)

/-- Differences of admissible sources remain admissible. -/
theorem Source.sub (hf : Source T U F) (hg : Source T U G) : Source T U (F - G) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨C,hC⟩ := hg.bounded
  refine ⟨hf.joint.sub hg.joint, A + C, fun s hs x v => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hA s hs x v) (hC s hs x v))

/-- A source yields the transport derivative of its primitive. -/
theorem Source.integral_flow (h : Source T U F) (ε : ℝ) {t : ℝ}
    (ht : t ∈ regularTimes T U) (y v : Vel) :
    HasDerivWithinAt (fun s => transportIntegral ε F s (freeX ε s y v) v)
      (F t (freeX ε t y v) v) (Icc 0 U) t := by
  simp only [transportIntegral_line]
  exact primitive_deriv (h.joint.line ε y v) (h.integrable ε y v) ht

end BoltzmannBlowup.Fluid.Mild
