module

public import BoltzmannBlowup.Fluid.Expansion.Bilinear

/-!
# Tensor contractions of velocity modes

The leading transport term of §2 (`sec:regular`) contains a trace-free
quadratic tensor. The second transport term also contains the third
Hermite tensor. Here we expose their traces explicitly, including all
three contractions in `hermite_contract`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

/-- Index of a velocity component. -/
abbrev Idx := Fin 3

/-- Array with one component index. -/
abbrev Row := Idx → ℝ

/-- Array with two component indices. -/
abbrev Table := Idx → Row

/-- Array with three component indices. -/
abbrev Cube := Idx → Table

/-- Contract a row with the velocity. -/
def form (a : Row) (v : Vel) : ℝ := ∑ i, v i * a i

/-- Contract a matrix with two velocities. -/
def quad (A : Table) (v : Vel) : ℝ := ∑ i, v i * form (A i) v

/-- Contract an array with three velocities. -/
def triple (B : Cube) (v : Vel) : ℝ := ∑ i, v i * quad (B i) v

/-- Contract a rank-two mode against a matrix. -/
def dual₂ (P : Vel → Vel → Vel → ℝ) (A : Table) (v : Vel) : ℝ :=
  ∑ i, ∑ j, A i j * P (axis i) (axis j) v

/-- Contract a rank-three mode against an array. -/
def dual₃ (P : Vel → Vel → Vel → Vel → ℝ) (B : Cube) (v : Vel) : ℝ :=
  ∑ i, ∑ j, ∑ k, B i j k * P (axis i) (axis j) (axis k) v

/-- The three distinct traces of a rank-three tensor, added as a row. -/
def traces (B : Cube) (i : Idx) : ℝ :=
  (∑ j, B i j j) + (∑ j, B j i j) + ∑ j, B j j i

/-- Evaluation on a row representing a velocity vector. -/
theorem form_eq_inner (u v : Vel) : form (fun i => u i) v = ⟪v, u⟫ := by
  simp only [form, PiLp.inner_apply, Real.inner_apply]

/-- The Euclidean metric in the coordinate frame. -/
theorem inner_axial (i j : Idx) : ⟪axis i, axis j⟫ = if i = j then 1 else 0 := by
  rw [inner_axis]
  simp [axis, EuclideanSpace.single, eq_comm]

/-- Contraction of the trace-free stress removes the diagonal part. -/
theorem stress_contract (A : Table) (v : Vel) :
    dual₂ stress A v = quad A v - (∑ i, A i i) * ‖v‖ ^ 2 / 3 := by
  simp only [dual₂, stress, inner_axis v, inner_axial,
    quad, form, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hji
      simp [Ne.symm hji]
    · simp

/-- The third tensor power evaluated on a coefficient array. -/
theorem cubic_contract (B : Cube) (v : Vel) :
    dual₃ cubic B v = triple B v := by
  simp only [dual₃, cubic, inner_axis, triple, quad, form, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

private theorem trace_contract (B : Cube) (v : Vel) :
    dual₃ cubicTrace B v = form (traces B) v := by
  have h₁ : (∑ i, ∑ j, ∑ k, B i j k * (⟪axis i, axis j⟫ * v k)) =
      ∑ k, v k * ∑ i, B i i k := by
    simp only [inner_axial, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_comm]
  have h₂ : (∑ i, ∑ j, ∑ k, B i j k * (⟪axis j, axis k⟫ * v i)) =
      ∑ i, v i * ∑ j, B i j j := by
    simp [inner_axial, ite_mul, mul_ite, Finset.mul_sum, mul_comm]
  have h₃ : (∑ i, ∑ j, ∑ k, B i j k * (⟪axis i, axis k⟫ * v j)) =
      ∑ j, v j * ∑ i, B i j i := by
    simp only [inner_axial, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_comm]
  simp only [dual₃, cubicTrace, inner_axis v, form, traces, mul_add, Finset.sum_add_distrib]
  rw [h₁, h₂, h₃]
  ring

/-- The cubic Hermite contraction subtracts the sum of all traces. -/
theorem hermite_contract (B : Cube) (v : Vel) :
    dual₃ hermite B v = triple B v - form (traces B) v := by
  rw [← cubic_contract, ← trace_contract]
  simp only [dual₃, hermite, mul_sub, Finset.sum_sub_distrib]

/-- The contracted fourth-order mode of a trace-free coefficient. -/
theorem quartic_contract {A : Table} (h : ∑ i, A i i = 0) (v : Vel) :
    dual₂ quartic A v = (C v - 1) * quad A v := by
  have h₁ := stress_contract A v
  rw [h, zero_mul, zero_div, sub_zero] at h₁
  rw [← h₁]
  simp only [dual₂, quartic, Finset.mul_sum, mul_left_comm]

end BoltzmannBlowup.Fluid.Expansion
