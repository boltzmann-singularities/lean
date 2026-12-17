module

public import Landau.Singularity.MovingHessian

/-!
# Derivatives of the incoming matrix

Section 4.5. The entries in the matrix differentiated in a fixed word
are smooth phase-space functions. For the incoming datum, the weighted
kernel estimates control each such derivative of spatial order 1, 2 or
3 by the corresponding Hⱼ*. The trace identity reduces the sum of the
diagonal entries to a scalar Coulomb integral.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

variable {n : ℕ} {s : ℝ}

/-- A word in unscaled directions applied to one coefficient of the matrix. -/
def Aword (s : ℝ) (F : Phase → ℝ) (I : Word n) (i j : Fin 3) : Phase → ℝ :=
  mixed I 1 (fun q => diffusion s F q i j)

/-- Trace of the matrix after applying a word. -/
def trWord (s : ℝ) (F : Phase → ℝ) (I : Word n) (q : Phase) : ℝ :=
  ∑ i, Aword s F I i i q

/-- All-order bounds on the incoming field at fixed scale. -/
theorem initial_bounds (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∀ k : ℕ, ∃ N : ℝ, NormBound k s N initial :=
  fun k => ⟨datumNormConst k, normBound_initial k hs.1.le hs.2⟩

/-- The incoming matrix is smooth for every positive remaining time. -/
theorem initial_matrix_smooth (hs : s ∈ Ioc (0 : ℝ) 1) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun p => diffusion s initial p i j) :=
  diffusion_smooth hs smooth_initial (initial_bounds hs) i j

/-- Commutation with the trace for the incoming matrix. -/
theorem trWord_initial (hs : s ∈ Ioc (0 : ℝ) 1) (I : Word n) (q : Phase) :
    trWord s initial I q = mixed I 1 (fun p => (diffusion s initial p).trace) q := by
  exact (mixed_sum I 1 Finset.univ (fun i p => diffusion s initial p i i)
    (fun i _ => initial_matrix_smooth hs i i) q).symm

/-- A second formula for the trace uses the scalar kernel 2/|u|. -/
theorem trWord_initial_integral (hs : s ∈ Ioc (0 : ℝ) 1) (I : Word n) (q : Phase) :
    trWord s initial I q = 2 * ∫ u, ‖u‖⁻¹ * mixed I 1 initial (shift s q u) := by
  have h := trace_diffusion
    (hasPotential_mixed_at hs smooth_initial (initial_bounds hs) I 1 q)
    (mixed_smooth I 1 smooth_initial).continuous.measurable
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ =>
    mixed_diffusion_at hs smooth_initial (initial_bounds hs) I 1 q i i

/-- Common constant for each of the Hⱼ* bounds on the incoming entries. -/
def initialCost (n : ℕ) : ℝ := 2 ^ n * datumNormConst n * (32 * π)

/-- Nonnegativity of the incoming constant. -/
theorem initialCost_nonneg (n : ℕ) : 0 ≤ initialCost n :=
  mul_nonneg (mul_nonneg (by positivity) (datumNormConst_nonneg _)) (by positivity)

/-- The bound on the incoming matrix at all three positive spatial
orders used in §4.5. -/
theorem initial_Aword_le (hs : s ∈ Ioc (0 : ℝ) 1) (I : Word n)
    (hI : wCount I ∈ Icc (1 : ℕ) 3) (q : Phase) (i j : Fin 3) :
    |Aword s initial I i j q| ≤ initialCost n * Hstar (wCount I) s := by
  have h (z : Phase) :
      |mixed I 1 initial z| ≤ P z.1 z.2 *
        (2 ^ n * datumNormConst n * D (bracket z.2) ^ wCount I + 0) :=
    (initial_mixed_bound I z).trans_eq (by ring)
  have hm := (mixed_smooth I 1 smooth_initial).continuous.measurable
  have hc := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n) (datumNormConst_nonneg n)
  rw [Aword, mixed_diffusion_at hs smooth_initial (initial_bounds hs)]
  exact (entry_convolution hs q hI hc le_rfl hm h i j).2.trans_eq (by unfold initialCost; ring)

/-- Smoothness of the differentiated matrix entries. -/
theorem initial_Aword_smooth (hs : s ∈ Ioc (0 : ℝ) 1) (I : Word n) (i j : Fin 3) :
    ContDiff ℝ ∞ (Aword s initial I i j) :=
  mixed_smooth I 1 (initial_matrix_smooth hs i j)

/-- Smoothness of the trace after differentiation. -/
theorem initial_trWord_smooth (hs : s ∈ Ioc (0 : ℝ) 1) (I : Word n) :
    ContDiff ℝ ∞ (trWord s initial I) :=
  ContDiff.sum fun i _ => initial_Aword_smooth hs I i i

end Landau.Singularity
