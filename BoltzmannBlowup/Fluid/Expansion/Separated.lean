module

public import BoltzmannBlowup.Fluid.Expansion.Control

/-!
# Finite sums of separated coefficients

All coefficients in the expansion of §2 (`sec:regular`, `eq:approx`)
are finite sums of products of spatial functions and velocity polynomials.
`Separated` expresses this property with uniform estimates in a parameter.
It is closed under products and addition. `Separated.controlled` converts
it into the estimates used by the energy comparison.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open Energy (Controlled)

/-- Finite sums of bounded spatial families times temperate velocity functions. -/
inductive Separated {ι : Type*} (S : ℝ) : (ι → Gas) → Prop
  | term {u : ι → Scalar} {P : Vel → ℝ}
      (hu : Spatial S u) (hP : Function.HasTemperateGrowth P) :
      Separated S (fun a t x v => u a t x * P v)
  | add {F G : ι → Gas} (hf : Separated S F) (hg : Separated S G) :
      Separated S (fun a t x v => F a t x v + G a t x v)

namespace Separated

variable {ι : Type*} {S : ℝ} {F G : ι → Gas} {u : ι → Scalar} {P : Vel → ℝ}

/-- Replace a coefficient by a pointwise equal expression. -/
theorem congr (h : Separated S F) (he : ∀ a t x v, F a t x v = G a t x v) :
    Separated S G := by
  have e : F = G := by ext a t x v; exact he a t x v
  exact e ▸ h

/-- Pure spatial coefficients are permitted. -/
theorem spatial (h : Spatial S u) : Separated S (fun a t x _ => u a t x) :=
  (term h (Function.HasTemperateGrowth.const (1 : ℝ))).congr fun _ _ _ _ => mul_one _

/-- Multiply by a velocity polynomial. -/
theorem mul_velocity (h : Separated S F) (hP : Function.HasTemperateGrowth P) :
    Separated S (fun a t x v => F a t x v * P v) := by
  induction h with
  | term hu hQ =>
    exact (term hu (hQ.mul hP)).congr fun _ _ _ _ => (mul_assoc _ _ _).symm
  | add _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun _ _ _ _ => (add_mul _ _ _).symm

/-- Multiply on the left by a velocity polynomial. -/
theorem velocity_mul (h : Separated S F) (hP : Function.HasTemperateGrowth P) :
    Separated S (fun a t x v => P v * F a t x v) :=
  (h.mul_velocity hP).congr fun _ _ _ _ => mul_comm _ _

private theorem mul_term (h : Separated S F) (hu : Spatial S u)
    (hP : Function.HasTemperateGrowth P) :
    Separated S (fun a t x v => F a t x v * (u a t x * P v)) := by
  induction h with
  | term hw hQ =>
    exact (term (hw.mul hu) (hQ.mul hP)).congr fun _ _ _ _ => mul_mul_mul_comm _ _ _ _
  | add _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun _ _ _ _ => (add_mul _ _ _).symm

/-- Product of two separated families. -/
theorem mul (hf : Separated S F) (hg : Separated S G) :
    Separated S (fun a t x v => F a t x v * G a t x v) := by
  induction hg with
  | term hu hP => exact hf.mul_term hu hP
  | add _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun _ _ _ _ => (mul_add _ _ _).symm

/-- Scalar multiplication. -/
theorem scale (h : Separated S F) (c : ℝ) :
    Separated S (fun a t x v => c * F a t x v) :=
  h.velocity_mul (Function.HasTemperateGrowth.const c)

/-- Division by a constant. -/
theorem div_const (h : Separated S F) (c : ℝ) :
    Separated S (fun a t x v => F a t x v / c) :=
  (h.mul_velocity (Function.HasTemperateGrowth.const c⁻¹)).congr
    fun _ _ _ _ => (div_eq_mul_inv _ _).symm

/-- Pointwise differences. -/
theorem sub (hf : Separated S F) (hg : Separated S G) :
    Separated S (fun a t x v => F a t x v - G a t x v) :=
  (hf.add (hg.scale (-1))).congr fun _ _ _ _ => by ring

/-- Pointwise squares. -/
theorem square (h : Separated S F) : Separated S (fun a t x v => F a t x v ^ 2) :=
  (h.mul h).congr fun _ _ _ _ => (sq _).symm

/-- Sum over the three coordinate indices. -/
theorem sum {f : Idx → ι → Gas} (h : ∀ i, Separated S (f i)) :
    Separated S (fun a t x v => ∑ i, f i a t x v) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-- Multiplication by a uniformly bounded parameter. -/
theorem parameter {c : ι → ℝ} {D : ℝ} (h : Separated S F) (hD : 0 ≤ D)
    (hc : ∀ a, |c a| ≤ D) : Separated S (fun a t x v => c a * F a t x v) := by
  induction h with
  | term hu hP => exact (term (hu.scale hD hc) hP).congr fun _ _ _ _ => mul_assoc _ _ _
  | add _ _ h₁ h₂ =>
    exact (h₁.add h₂).congr fun _ _ _ _ => (mul_add _ _ _).symm

/-- Restore the square root weight and obtain uniform spatial energy bounds. -/
theorem controlled (h : Separated S F) :
    ∃ D, 0 ≤ D ∧ ∀ a, Controlled S (liftWeight (F a)) D := by
  induction h with
  | term hu hP => exact controlled_tensor hu hP
  | @add f g _ _ hf hg =>
    obtain ⟨B, hB, hb⟩ := hf
    obtain ⟨D, hD, hd⟩ := hg
    refine ⟨2 * (B + D), by positivity, fun a => ?_⟩
    have e : liftWeight (fun t x v => f a t x v + g a t x v) =
        fun t x v => liftWeight (f a) t x v + liftWeight (g a) t x v := by
      ext t x v
      exact mul_add _ _ _
    rw [e]
    exact controlled_add (hb a) (hd a)

end Separated

end BoltzmannBlowup.Fluid.Expansion
