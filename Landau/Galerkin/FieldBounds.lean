module

public import Landau.Bernstein.Energy
public import Landau.Bernstein.Leibniz
public import Landau.Joint.Differential
public import Landau.Linear.Smooth

/-!
# Uniform bounds for the columns of the Galerkin equation

In §3.1, immediately after (3.3) (`eq:delay`), the diffusion matrix
is written as the sum of three column squares. On a compact time
interval the derivatives of each column through any prescribed order
have a common finite bound, by joint continuity and a fixed compact
support. The constants do not depend on the Fourier projection.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff
namespace Landau.Galerkin
open Bernstein

/-- A component of one column in the six unscaled coordinate directions. -/
def entry (W : Phase → Phase) (i : Direction) (x : Phase) : ℝ := phaseCoord (W x) i

/-- The i,j entry of the rank-one matrix with column W. -/
def pairEntry (W : Phase → Phase) (i j : Direction) (x : Phase) : ℝ :=
  entry W i x * entry W j x

/-- Bounds on a single column through all the orders used in the commutator. -/
structure ColumnBound (m : ℕ) (B : ℝ) (W : Phase → Phase) : Prop where
  /-- Harmless enlargement of the bound. -/
  one : 1 ≤ B
  /-- Smoothness of every coordinate. -/
  smooth : ∀ i, ContDiff ℝ ∞ (entry W i)
  /-- Uniform bound through the prescribed order. -/
  deriv : ∀ ⦃n : ℕ⦄, n ≤ m → ∀ (I : Word n) (i : Direction) (x : Phase),
    |mixed I 1 (entry W i) x| ≤ B

variable {a b B : ℝ} {K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {W : Phase → Phase} {m n : ℕ}

/-- Passing to an entry preserves spatial smoothness on a closed time interval. -/
theorem entry_spatiallySmooth {W : ℝ → Phase → Phase}
    (hW : Linear.SpatiallySmooth a b W) (i : Direction) :
    Linear.SpatiallySmooth a b (fun t => entry (W t) i) := by
  simpa only [Joint.coordinate_apply] using! hW.postcomp (Joint.coordinate i)

private theorem bound_single {W : ℝ → Phase → Phase}
    (hW : Linear.SpatiallySmooth a b W) (hK : IsCompact K)
    (hout : ∀ t ∈ Icc a b, ∀ x ∉ K, W t x = 0) (i : Direction) (I : Word n) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |mixed I 1 (entry (W t) i) x| ≤ |C| := by
  have he := entry_spatiallySmooth hW i
  have hc : ContinuousOn (fun p : ℝ × Phase => mixed I 1 (entry (W p.1) i) p.2)
      (Icc a b ×ˢ univ) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ (dir 1 ∘ I)).continuous
      |>.comp_continuousOn (he.joint n)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono (Subset.refl _) (subset_univ _)))
  refine ⟨C, fun t ht x => ?_⟩
  by_cases hx : x ∈ K
  · exact (Real.norm_eq_abs _).symm.trans_le
      ((hC (t, x) ⟨ht, hx⟩).trans (le_abs_self C))
  · have heq : entry (W t) i =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [entry, hout t ht y hy, ← Joint.coordinate_apply, map_zero]
      rfl
    have hz : iteratedFDeriv ℝ n (entry (W t) i) x = 0 := by
      by_contra hn
      exact notMem_tsupport_iff_eventuallyEq.mpr heq
        (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := entry (W t) i) n hn)
    simp [mixed, hz]

/-- A single field bound works simultaneously at all times, on the
whole space and for each of the three columns. -/
theorem exists_columnBound (hV : ∀ l, Linear.SpatiallySmooth a b (V l)) (hK : IsCompact K)
    (hout : ∀ l t, t ∈ Icc a b → ∀ x ∉ K, V l t x = 0) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ l t, t ∈ Icc a b → ColumnBound m B (V l t) := by
  let ι := Fin 3 × Direction × Index m
  have h (y : ι) := bound_single (hV y.1) hK (hout y.1) y.2.1 y.2.2.2
  choose C hC using h
  let B := 1 + ∑ y : ι, |C y|
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨B, hB, fun l t ht => ⟨hB, fun i => (entry_spatiallySmooth (hV l) i).smooth t ht, ?_⟩⟩
  intro n hn I i x
  let y : ι := (l, i, indexOf hn I)
  exact (hC y t ht x).trans ((Finset.single_le_sum (f := fun y : ι => |C y|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans (le_add_of_nonneg_left zero_le_one))

namespace ColumnBound

variable (h : ColumnBound m B W)
include h

/-- Smoothness of each entry of a column square. -/
theorem pair_smooth (i j : Direction) : ContDiff ℝ ∞ (pairEntry W i j) :=
  (h.smooth i).mul (h.smooth j)

/-- A bound on every differentiated rank-one matrix entry. -/
theorem pair_le (hn : n ≤ m) (I : Word n) (i j : Direction) (x : Phase) :
    |mixed I 1 (pairEntry W i j) x| ≤ 2 ^ m * B ^ 2 := by
  refine (abs_mixed_mul_le I 1 (Eventually.of_forall fun _ => (h.smooth i).contDiffAt)
    (Eventually.of_forall fun _ => (h.smooth j).contDiffAt) (B := B ^ 2) (q := x) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (sq_nonneg _))
  intro l r J L hlr _
  rw [abs_mul, sq]
  exact mul_le_mul (h.deriv (by omega) J i x) (h.deriv (by omega) L j x)
    (abs_nonneg _) (zero_le_one.trans h.one)

end ColumnBound
end Landau.Galerkin
