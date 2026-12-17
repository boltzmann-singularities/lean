module

public import Boltzmann.Spherical.Statement
public import Boltzmann.ChallengeStatement.Original

/-!
# Equivalence of the full-sphere and polar formulations

A continuous density on an initial slab has continuous velocity slices.
Hence the equivalence of the collision values in `eq:boltz` (1.1)
applies at every ordinary time for every competitor. We keep all
functions and constants fixed in passing between the two versions of
`theo:main` and the results of `sec:consequences`.

See `Agreement.focusing_iff` and `Agreement.schwartz_iff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open Set

variable {p γ s : ℝ} {N : Bool} {b : ℝ → ℝ} {g : Vel → Vel → ℝ} {f : Gas}

/-- The same distributional source works in both angular descriptions. -/
theorem Agreement.solution_iff (h : Agreement γ N b) {S : Set ℝ} (hS : S ⊆ Icc 0 2) :
    Solution γ N b g f S ↔ BoltzmannChallenge.Solution γ N (density b) g f S := by
  constructor
  · rintro ⟨hi, hn, hc, q, hw, hq⟩
    refine ⟨hi, hn, hc, q, hw, fun t ht x v => ?_⟩
    exact ⟨(h _ (Uniqueness.OnSlab.velocity hc (hS ht) x) v _).mp (hq t ht x v).1,
      (hq t ht x v).2⟩
  · rintro ⟨hi, hn, hc, q, hw, hq⟩
    refine ⟨hi, hn, hc, q, hw, fun t ht x v => ?_⟩
    exact ⟨(h _ (Uniqueness.OnSlab.velocity hc (hS ht) x) v _).mpr (hq t ht x v).1,
      (hq t ht x v).2⟩

/-- Uniqueness in either angular description implies uniqueness in the other. -/
theorem Agreement.unique_iff (h : Agreement γ N b) :
    UniqueSolution p γ N b g f ↔
      BoltzmannChallenge.UniqueSolution p γ N (density b) g f := by
  constructor
  · intro hu T hT a hi hn hc hq hd hb
    refine hu T hT a hi hn hc ?_ hd hb
    intro t ht ht' x v
    obtain ⟨q, hval, hline⟩ := hq t ht ht' x v
    have hs := Uniqueness.OnSlab.velocity hc (Ioo_subset_Icc_self ht) x
    exact ⟨q, (h _ hs v q).mpr hval, hline⟩
  · intro hu T hT a hi hn hc hq hd hb
    refine hu T hT a hi hn hc ?_ hd hb
    intro t ht ht' x v
    obtain ⟨q, hval, hline⟩ := hq t ht ht' x v
    have hs := Uniqueness.OnSlab.velocity hc (Ioo_subset_Icc_self ht) x
    exact ⟨q, (h _ hs v q).mp hval, hline⟩

/-- The full-sphere problem and the polar-angle problem assert the
same conclusions for the same analytic profiles and competitors. -/
theorem Agreement.focusing_iff (h : Agreement γ N b) :
    Focusing p γ s N b ↔ BoltzmannChallenge.Focusing p γ s N (density b) := by
  have hs : {t ∈ Icc (0 : ℝ) 2 | t ≠ 1 ∨ 1 ≤ BoltzmannChallenge.k p γ s} ⊆ Icc 0 2 :=
    fun _ ht => ht.1
  simp only [Focusing, BoltzmannChallenge.Focusing, h.solution_iff hs, h.unique_iff]

/-- Identifying the signed integrals keeps the entire doubly indexed
Schwartz family, including the uniform large-radius estimates. -/
theorem Agreement.schwartz_iff (h : Agreement γ N b) :
    SchwartzApproximation p γ s N b ↔
      BoltzmannChallenge.SchwartzApproximation p γ s N (density b) := by
  simp only [SchwartzApproximation, BoltzmannChallenge.SchwartzApproximation,
    h.solution_iff (Subset.refl _)]

end Boltzmann.Spherical
