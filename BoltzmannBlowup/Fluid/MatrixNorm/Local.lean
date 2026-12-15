module

public import BoltzmannBlowup.Fluid.MatrixNorm.Basic
public import BoltzmannBlowup.Fluid.Rough.Local

/-!
# The H¹ norm on each spatial ball

The bounded-density alternative of Theorem 1 (iv), `th:main`, uses
the square root of the sum of the L² squares of the field and its
gradient. We work with an arbitrary spatial measure to allow the
restriction to each ball. The identity `FiniteH1.h1Norm_integral`
expands the norm as a single square integral. Theorem
`tendsto_h1Norm` combines the limits of the columns into the
corresponding H¹ limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.MatrixNorm

open CompactProfile Rough

/-- Finiteness of the L² norms of a field and its three proposed
gradient columns. Weak differentiation is checked separately. -/
structure FiniteH1 (μ : Measure Vel) (A : Data) : Prop where
  /-- The field is in L². -/
  value : MemLp A.1 2 μ
  /-- Each column is in L². -/
  column : ∀ i, MemLp (A.2 i) 2 μ

/-- The usual inhomogeneous norm with the Euclidean gradient matrix. -/
def h1Norm (μ : Measure Vel) (A : Data) : ℝ :=
  Real.sqrt ((eLpNorm A.1 2 μ).toReal ^ 2 + (eLpNorm (tensor A.2) 2 μ).toReal ^ 2)

variable {μ : Measure Vel} {A : Data}

private theorem square_integrable {E : Type*} [NormedAddCommGroup E] {u : Vel → E}
    (hu : MemLp u 2 μ) : Integrable (fun x => ‖u x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

private theorem l2_sq {E : Type*} [NormedAddCommGroup E] {u : Vel → E} (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [real_eLpNorm_eq hu (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  simp only [Real.rpow_two]

/-- Finiteness for the three columns gives the full matrix in L². -/
theorem FiniteH1.matrix_mem (ha : FiniteH1 μ A) : MemLp (tensor A.2) 2 μ := by
  have hm : AEMeasurable (fun x i => A.2 i x) μ :=
    AEMeasurable.of_eval fun i => (ha.column i).aemeasurable
  have ht : AEStronglyMeasurable (tensor A.2) μ :=
    (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hm.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm ht]
  simp_rw [tensor_sq]
  exact integrable_finsetSum _ (fun i _ => square_integrable (ha.column i))

/-- The square of the L² matrix norm is the sum of the squared L²
norms of the gradient columns, also for restricted measures. -/
theorem FiniteH1.matrix_sq (ha : FiniteH1 μ A) :
    (eLpNorm (tensor A.2) 2 μ).toReal ^ 2 = ∑ i, (eLpNorm (A.2 i) 2 μ).toReal ^ 2 := by
  rw [l2_sq ha.matrix_mem]
  simp_rw [tensor_sq]
  rw [integral_finsetSum _ (fun i _ => square_integrable (ha.column i))]
  exact Finset.sum_congr rfl fun i _ => (l2_sq (ha.column i)).symm

/-- The local H¹ norm in terms of the four component norms. -/
theorem FiniteH1.h1Norm_eq (ha : FiniteH1 μ A) :
    h1Norm μ A =
      Real.sqrt ((eLpNorm A.1 2 μ).toReal ^ 2 + ∑ i, (eLpNorm (A.2 i) 2 μ).toReal ^ 2) := by
  rw [h1Norm,ha.matrix_sq]

/-- Integrability of the full H¹ energy density. -/
theorem FiniteH1.integrable (ha : FiniteH1 μ A) :
    Integrable (fun x => ‖A.1 x‖ ^ 2 + ∑ i, ∑ j, (A.2 i x j) ^ 2) μ := by
  simp_rw [← tensor_entries]
  exact (square_integrable ha.value).add (square_integrable ha.matrix_mem)

/-- The H¹ norm is exactly the square root of the integral of the
squared field and all nine squared gradient entries. -/
theorem FiniteH1.h1Norm_integral (ha : FiniteH1 μ A) :
    h1Norm μ A = Real.sqrt (∫ x, ‖A.1 x‖ ^ 2 + ∑ i, ∑ j, (A.2 i x j) ^ 2 ∂μ) := by
  simp_rw [← tensor_entries]
  rw [h1Norm,l2_sq ha.value,l2_sq ha.matrix_mem,
    integral_add (square_integrable ha.value) (square_integrable ha.matrix_mem)]

/-- Vanishing of the four L² norms implies vanishing of the H¹ norm. -/
theorem tendsto_h1Norm {α : Type*} {l : Filter α} {a : α → Data}
    (hm : ∀ᶠ t in l, FiniteH1 μ (a t))
    (hv : Tendsto (fun t => (eLpNorm (a t).1 2 μ).toReal) l (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => (eLpNorm ((a t).2 i) 2 μ).toReal) l (𝓝 0)) :
    Tendsto (fun t => h1Norm μ (a t)) l (𝓝 0) := by
  have hs := tendsto_finsetSum (f := fun i t => (eLpNorm ((a t).2 i) 2 μ).toReal ^ 2)
    (a := fun _ => (0:ℝ) ^ 2) Finset.univ (fun i _ => (hd i).pow 2)
  have h := ((hv.pow 2).add hs).sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_add, Real.sqrt_zero] at h
  exact h.congr' (hm.mono fun _ ht => ht.h1Norm_eq.symm)

end BoltzmannBlowup.Fluid.MatrixNorm
