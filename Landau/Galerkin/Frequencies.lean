module

public import Landau.Galerkin.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Int.Interval

/-!
# Symmetric finite Fourier expansions for §3.1

We retain precisely the integral frequencies with Euclidean length
at most N. Both signs are included. The real and imaginary parts of
the complex characters will provide the real expansion, with the
constant mode included once and its sine equal to zero.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace Landau.Galerkin

/-- Frequencies in the six coordinates of phase space. -/
abbrev Lattice := Direction → ℤ

/-- Squared Euclidean length, measured in the frequency lattice. -/
def lengthSq (k : Lattice) : ℕ := ∑ i, (k i).natAbs ^ 2

/-- Integer frequencies inside the closed Euclidean ball of radius N. -/
def frequencies (N : ℕ) : Finset Lattice :=
  (Fintype.piFinset fun _ : Direction => Finset.Icc (-(N : ℤ)) N).filter
    (fun k => lengthSq k ≤ N ^ 2)

/-- The auxiliary coordinate bounds are automatic in a Euclidean ball. -/
theorem mem_frequencies {k : Lattice} {N : ℕ} :
    k ∈ frequencies N ↔ lengthSq k ≤ N ^ 2 := by
  rw [frequencies, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : (k i).natAbs ^ 2 ≤ lengthSq k :=
    Finset.single_le_sum (f := fun i => (k i).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hp : (k i).natAbs ≤ N := by nlinarith [hi.trans h]
  rw [Finset.mem_Icc]
  omega

/-- Every frequency occurs in the expansion together with its negative. -/
theorem neg_mem_frequencies {k : Lattice} {N : ℕ} :
    -k ∈ frequencies N ↔ k ∈ frequencies N := by
  simp [mem_frequencies, lengthSq]

/-- Reindexing this finite expansion by negation does not change the sum. -/
theorem sum_neg_frequency {E : Type*} [AddCommMonoid E] (N : ℕ) (f : Lattice → E) :
    ∑ k ∈ frequencies N, f (-k) = ∑ k ∈ frequencies N, f k :=
  Finset.sum_nbij' (-·) (-·) (fun _ hk => neg_mem_frequencies.mpr hk)
    (fun _ hk => neg_mem_frequencies.mpr hk) (fun k _ => neg_neg k) (fun k _ => neg_neg k)
    (fun _ _ => rfl)

/-- The frequency sets exhaust the lattice in the finite-subset filter. -/
theorem tendsto_frequencies : Tendsto frequencies atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  change ∀ᶠ N in atTop, ∀ ⦃k⦄, k ∈ s → k ∈ frequencies N
  refine (s.eventually_all (p := fun k N => k ∈ frequencies N)).mpr ?_
  intro k _
  filter_upwards [eventually_ge_atTop (lengthSq k)] with N hN
  exact mem_frequencies.mpr (hN.trans (Nat.le_self_pow (by decide) _))

/-- The unit torus uses the probability Haar measure in the Fourier API. -/
local instance fourierCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Orthogonality of the complex characters with the integral written out. -/
theorem torus_orthogonality (k l : Lattice) :
    (∫ x : UnitAddTorus Direction,
      UnitAddTorus.mFourier l x * conj (UnitAddTorus.mFourier k x)) =
      if k = l then (1 : ℂ) else 0 := by
  simpa only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp] using
    (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) k l

end Landau.Galerkin
