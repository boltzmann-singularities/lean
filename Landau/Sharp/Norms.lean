module

public import Landau.Construction.Classical
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Supremum norms of the physical derivatives

The paragraph after Theorem 1 compares the time derivative at fixed
position to the material derivative in (1.1). We keep boundedness of
the three functions explicit, since a supremum in ℝ alone would not
record this. The time derivative is taken from the right at zero.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Asymptotics

namespace Landau

/-- Supremum of the absolute values over the whole phase space. -/
def phaseSup (F : Vel → Vel → ℝ) : ℝ := ⨆ q : Phase, |F q.1 q.2|

/-- Finiteness of the supremum norm. -/
def PhaseBounded (F : Vel → Vel → ℝ) : Prop :=
  BddAbove (range (fun q : Phase => |F q.1 q.2|))

/-- Partial time derivative in a fixed spatial frame. -/
def partialTime (f : Gas) (t : ℝ) (x v : Vel) :=
  derivWithin (fun r => f r x v) (Ico 0 1) t

/-- The streaming term v ⋅ ∇ₓf at a physical point. -/
def streaming (f : Gas) (t : ℝ) (x v : Vel) := fderiv ℝ (fun y => f t y v) x v

/-- Away from the initial time this is the ordinary time derivative. -/
theorem partialTime_eq_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (f : Gas) (x v : Vel) :
    partialTime f t x v = deriv (fun r => f r x v) t :=
  derivWithin_of_mem_nhds (Ico_mem_nhds ht.1 ht.2)

/-- The material derivative is the sum of the two terms of the transport operator. -/
theorem transportDerivative_eq (f : Gas) (t : ℝ) (x v : Vel) :
    transportDerivative f t x v = partialTime f t x v + streaming f t x v := rfl

/-- No streaming term is present at zero velocity. -/
@[simp] theorem streaming_zero (f : Gas) (t : ℝ) (x : Vel) : streaming f t x 0 = 0 := by
  simp [streaming]

variable {F G : Vel → Vel → ℝ} {C : ℝ}

/-- A uniform pointwise bound ensures finiteness. -/
theorem phaseBounded_of_le (h : ∀ x v, |F x v| ≤ C) : PhaseBounded F :=
  ⟨C, by rintro _ ⟨q, rfl⟩; exact h q.1 q.2⟩

/-- A uniform pointwise bound passes to the supremum. -/
theorem phaseSup_le (h : ∀ x v, |F x v| ≤ C) : phaseSup F ≤ C :=
  ciSup_le (fun q => h q.1 q.2)

/-- Any fixed point gives a lower bound on the supremum. -/
theorem PhaseBounded.le (h : PhaseBounded F) (x v : Vel) : |F x v| ≤ phaseSup F :=
  le_ciSup h (x, v)

/-- A finite supremum norm is nonnegative. -/
theorem PhaseBounded.nonneg (h : PhaseBounded F) : 0 ≤ phaseSup F :=
  (abs_nonneg _).trans (h.le 0 0)

/-- Uniform bounds on a difference bound the difference of the two norms. -/
theorem abs_phaseSup_sub_le (hF : PhaseBounded F) (hG : PhaseBounded G)
    (h : ∀ x v, |F x v - G x v| ≤ C) : |phaseSup F - phaseSup G| ≤ C := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · refine phaseSup_le fun x v => ?_
    linarith only [h x v, hG.le x v, abs_sub_abs_le_abs_sub (F x v) (G x v)]
  · refine phaseSup_le fun x v => ?_
    have h' := h x v
    rw [abs_sub_comm] at h'
    linarith only [h', hF.le x v, abs_sub_abs_le_abs_sub (G x v) (F x v)]

/-- The growth scale in the paragraph after Theorem 1. -/
def sharpScale (ε t : ℝ) := ε ^ 2 * Real.log (M (1 - t)) ^ (1 / 4 : ℝ)

/-- The two-sided bounds after Theorem 1. A is a uniform constant for
the first-order spatial term. The constants in the last field concern
the indicated limit at fixed positive amplitude. -/
structure SharpDerivativeBounds (ε A : ℝ) (f : Gas) : Prop where
  /-- Positive amplitude. -/
  pos : 0 < ε
  /-- All three suprema are genuine finite norms, including at time zero. -/
  bounded : ∀ t ∈ Ico (0 : ℝ) 1, PhaseBounded (partialTime f t) ∧
    PhaseBounded (transportDerivative f t) ∧ PhaseBounded (streaming f t)
  /-- The streaming norm is bounded uniformly up to focusing. -/
  transport : ∀ t ∈ Ico (0 : ℝ) 1, phaseSup (streaming f t) ≤ A * ε
  /-- Two-sided bounds with common constants for the two time derivatives. -/
  rates : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t in 𝓝[<] (1 : ℝ),
    a * sharpScale ε t ≤ phaseSup (partialTime f t) ∧
    phaseSup (partialTime f t) ≤ b * sharpScale ε t ∧
    a * sharpScale ε t ≤ phaseSup (transportDerivative f t) ∧
    phaseSup (transportDerivative f t) ≤ b * sharpScale ε t

end Landau
