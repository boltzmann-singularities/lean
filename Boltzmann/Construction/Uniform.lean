module

public import Boltzmann.Construction.Barrier
public import Boltzmann.Construction.PhaseExpansion

/-!
# Consequences of the word estimates

Section 4, (4.6) `eq:uniform`. A whole family can include all the regularisations
and all small amplitudes. The error estimate is deduced from the transport
estimate with the same power of the amplitude. The deductions here use ordinary
phase derivatives in the Cartesian product norm.

Main declarations
* `UniformWords`
* `UniformWords.error`
* `UniformWords.phase_error`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Geometry Set
open scoped ContDiff

variable {α : Type*} {F G : α → Gas} {p η t : ℝ} {ε : α → ℝ}

/-- Word estimates through every order, with a common amplitude threshold.
The derivative estimate is in moving coordinates away from time one. -/
structure UniformWords (p η : ℝ) (ε : α → ℝ) (F : α → Gas)
    (D : Gas := E η) : Prop where
  /-- Smooth phase slices on the closed slab. -/
  smooth : PhaseSmooth F
  /-- Continuity at all times along characteristics. -/
  continuous : ∀ I a y v,
    ContinuousOn (fun t => word I (F a) t (y + t • v) v) (Icc 0 2)
  /-- The first estimate of `eq:uniform`. -/
  words : ∀ I, Envelope (fun a t x v => ε a * W p t x v) (fun a => word I (F a))
  /-- The second estimate of `eq:uniform`. -/
  transport : ∀ I, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ y v,
    DifferentiableAt ℝ (fun r => word I (F a) r (y + r • v) v) t ∧
    |alongDerivative (word I (F a)) t y v| ≤
      C * ε a ^ 2 * D t (y + t • v) v * W p t (y + t • v) v

/-- A word acts only on the indicated slice. -/
theorem word_congr {f g : Gas} (h : f t = g t) (I : List TransportField) :
    word I f t = word I g t := by
  induction I with
  | nil => exact h
  | cons Z I ih => funext x v; simp only [word_cons, TransportField.act, ih]

/-- Linearity under subtraction of smooth profiles. -/
theorem word_sub {f g : Gas} (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hg : ContDiff ℝ ∞ (fun z : Vel × Vel => g t z.1 z.2)) (I : List TransportField) :
    word I (f - g) t = word I f t - word I g t := by
  induction I with
  | nil => rfl
  | cons Z I ih =>
    funext x v
    simp only [word_cons, TransportField.act, ih, Pi.sub_apply]
    rw [fderiv_fun_sub ((word_contDiff hf I).differentiable (by simp) (x,v))
      ((word_contDiff hg I).differentiable (by simp) (x,v))]
    rfl

/-- The third estimate of `eq:uniform`, comparing to any smooth free family
with the given initial values. -/
theorem UniformWords.error (h : UniformWords p η ε F) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hG : ∀ a t, ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2))
    (hf : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (h₀ : ∀ a, F a 0 = G a 0) (I : List TransportField) :
    Envelope (fun a t x v => ε a ^ 2 * W p t x v) (fun a => word I (F a - G a)) := by
  obtain ⟨C, hC, hd⟩ := h.transport I
  refine ⟨16 / (1 - η) * C, mul_nonneg (div_nonneg (by norm_num) (by linarith)) hC,
    fun a t ht x v => ?_⟩
  have he := uniform_error_of_transport hη₀ hη hC (word I (F a)) (ε a)
    (h.continuous I a) (hd a) ht x v
  have hfree := word_free_transport (hG a) (hf a) I t (x - t • v) v
  rw [sub_add_cancel] at hfree
  rw [word_congr (h₀ a) I, ← hfree] at he
  simp only [word_sub (h.smooth a t ht) (hG a t), Pi.sub_apply]
  exact he.trans_eq (by ring)

/-- First phase derivative estimates of `eq:approx` at time order zero. -/
theorem UniformWords.phase {D : Gas} (h : UniformWords p η ε F D) (hε : ∀ a, 0 ≤ ε a) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F a) t x v‖ ≤ C * (ε a * W p t x v) :=
  phaseD_envelope (fun a t x v => mul_nonneg (hε a) (W_pos p t x v).le) h.smooth h.words j

/-- Phase derivatives of the error at time order zero. -/
theorem UniformWords.phase_error (h : UniformWords p η ε F) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hG : ∀ a t, ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2))
    (hf : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (h₀ : ∀ a, F a 0 = G a 0) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F a - G a) t x v‖ ≤ C * (ε a ^ 2 * W p t x v) :=
  phaseD_envelope (F := fun a => F a - G a)
    (fun a t x v => mul_nonneg (sq_nonneg (ε a)) (W_pos p t x v).le)
    (fun a t ht => (h.smooth a t ht).sub (hG a t)) (h.error hη₀ hη hG hf h₀) j

end Boltzmann
