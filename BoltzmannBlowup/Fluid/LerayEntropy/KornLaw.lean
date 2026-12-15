module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornMoll

/-!
# Spatial derivative laws for the limiting velocity

For Remark 4 of `sec:conclude`, `StressLaw` identifies the collision
stress by its action on test functions. The spatial test formulation
holds for almost every time, allowing the exceptional set to depend
on the test. The full gradient in `WeakGradient` is tested on space-time
and square integrable over the entire positive half-line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging
open Pressure (D)

/-- Real matrix components as space-time fields. -/
abbrev MatrixField := Fin 3 → Fin 3 → ST → ℝ

/-- A space-time component of the fluid field. -/
def fieldComponent (u : Field) (j : Fin 3) (z : ST) := u z.1 z.2 j

/-- The spatial derivative of a space-time test. -/
def testD (i : Fin 3) (φ : ST → ℝ) (z : ST) :=
  D i (fun x => φ (z.1,x)) z.2

/-- Distributional law identifying the stress with minus twice the sum of the velocity
gradient and its transpose. The factor two is the viscosity. -/
def StressLaw (u : Field) (S : MatrixField) : Prop :=
  ∀ i j, ∀ φ : Vel → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ᵐ t ∂volume.restrict (Ici 0), (∫ x, S i j (t,x) * φ x) =
      2 * ((∫ x, u t x j * D i φ x) + ∫ x, u t x i * D j φ x)

/-- Spatial weak gradient, with the first index denoting differentiation. -/
structure WeakGradient (u : Field) (G : MatrixField) : Prop where
  /-- Each component is jointly measurable. -/
  meas : ∀ i j, Measurable (G i j)
  /-- Square integrability over the entire future time axis. -/
  mem : ∀ i j, MemLp (G i j) 2 future
  /-- Spatial weak differentiation on every finite time slab. -/
  weak : ∀ i j U, 0 ≤ U → ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, G i j z * φ z ∂slab U) =
      -(∫ z, fieldComponent u j z * testD i φ z ∂slab U)

namespace Korn

variable {u : Field} {S : MatrixField} {U B : ℝ}

/-- The hypotheses needed by the distributional Korn inequality. -/
structure Data (u : Field) (S : MatrixField) (B : ℝ) : Prop where
  /-- Measurability of the velocity components. -/
  value_meas : ∀ j, Measurable (fieldComponent u j)
  /-- Finite kinetic energy on each finite time slab. -/
  value_mem : ∀ j U, 0 ≤ U → MemLp (fieldComponent u j) 2 (slab U)
  /-- Measurability of the stress components. -/
  stress_meas : ∀ i j, Measurable (S i j)
  /-- Finite stress norm on each finite time slab. -/
  stress_mem : ∀ i j U, 0 ≤ U → MemLp (S i j) 2 (slab U)
  /-- Uniform stress bound on all time intervals. -/
  stress_bound : ∀ U, 0 ≤ U → (∫ z, matrixSq S z ∂slab U) ≤ B
  /-- Weak stress identity. -/
  law : StressLaw u S

/-- Construct the data from the uniformly entropic sequence and the stress identity. -/
theorem of_convergence {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {C : ℝ}
    (hc : Convergence e F h q) (ha : Family e F C)
    (hs : StressLaw (velocity h) (stressField q)) :
    Data (velocity h) (stressField q) (4*C) where
  value_meas j := (EuclideanSpace.proj j : Vel →L[ℝ] ℝ).continuous.measurable.comp
    hc.velocity_meas
  value_mem j _ hU := (hc.velocity_mem hU).continuousLinearMap_comp
    (EuclideanSpace.proj j : Vel →L[ℝ] ℝ)
  stress_meas := hc.stress_meas
  stress_mem i j _ hU := hc.stress_mem hU i j
  stress_bound _ := hc.stress_uniform ha
  law := hs

/-- Square integrability for all components implies integrability of the squared
matrix norm and permits rearranging sums and integrals. -/
theorem matrix_integral {μ : Measure ST} (h : ∀ i j, MemLp (S i j) 2 μ) :
    Integrable (matrixSq S) μ ∧
      (∫ z, matrixSq S z ∂μ) = ∑ i, ∑ j, ∫ z, S i j z ^ 2 ∂μ := by
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ∑ j, S i j z ^ 2) μ :=
    integrable_finsetSum _ fun j _ => (h i j).integrable_sq
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold matrixSq
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ (fun j _ => (h i j).integrable_sq)

/-- Almost every velocity slice belongs to L². -/
theorem Data.slice (hd : Data u S B) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ j, MemLp (fun y => u t y j) 2 volume :=
  ae_all_iff.mpr fun j => slice_mem (hd.value_meas j) (hd.value_mem j U hU)

end Korn

end BoltzmannBlowup.Fluid.LerayEntropy
