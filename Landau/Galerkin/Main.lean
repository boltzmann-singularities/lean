module

public import Landau.Galerkin.Cauchy
public import Landau.Galerkin.Convergence
public import Landau.Galerkin.ODE
public import Landau.Galerkin.Limit

/-!
# The linear existence theorem by Fourier–Galerkin approximation

Section 3.1 of the manuscript. All estimates hold on the closed time
slab and all spatial derivatives of the limit are continuous there.
For the spatial Sobolev norms the argument gives convergence of the
entire sequence with a quantitative rate. The compact support of the
limit follows from the equation off the support of the data.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

variable {a b : ℝ} {K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F : ℝ → Phase → ℝ}

/-- The Fourier solution of the linear problem on any cube containing
the data in its interior, with convergence in every spatial order. -/
theorem Slab.fourier_limit (H : Slab a b K V F) {c : Cube} (hK : K ⊆ interior c.region) :
    ∃ (U : ℕ → ℝ → Phase → ℝ) (u : ℝ → Phase → ℝ),
      (∀ n, GalerkinSolution (c.fourier n) a b V F (U n)) ∧
      SpatiallySmooth a b u ∧ (∀ x, u a x = 0) ∧
      (∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) ∧
      (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (rhs V F u t x) (Icc a b) t) ∧
      (∀ {k : ℕ} (I : Word k), TendstoUniformlyOn
        (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2)
        (fun z => mixed I 1 (u z.1) z.2) atTop (Icc a b ×ˢ c.region)) ∧
      (∀ m, TendstoUniformlyOn (fun n t => energySq c.region m (U n t - u t))
        (fun _ => 0) atTop (Icc a b)) ∧
      (∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ t ∈ Icc a b,
        energySq c.region m (U N t - u t) ≤ C / (N : ℝ) ^ 2) := by
  choose U hU using fun n => H.exists_solution c.compact (c.fourier n)
  obtain ⟨u, hu, h₀, hout, he, hc⟩ := H.exists_limit c.compact hK hU
    (fun I => H.cauchy hK hU I) (fun I => H.remainder_words hK hU I)
  have hs (t : ℝ) (ht : t ∈ Icc a b) : tsupport (u t) ⊆ K := by
    refine closure_minimal ?_ H.compact.isClosed
    exact fun x hx => by_contra fun h => hx (hout t ht x h)
  exact ⟨U, u, hU, hu, h₀, hout, he, hc,
    H.convergence hK hU hu (funext h₀) he hs,
    H.convergence_rate hK hU hu (funext h₀) he hs⟩

/-- The linear increment used at each join of the delayed construction. -/
theorem exists_solution (a b : ℝ) (V : Fin 3 → ℝ → Phase → Phase) (F : ℝ → Phase → ℝ)
    (hV : ∀ i, SpatiallySmooth a b (V i)) (hF : SpatiallySmooth a b F)
    (K : Set Phase) (hK : IsCompact K)
    (hs : ∀ t ∈ Icc a b, ∀ x ∉ K, F t x = 0 ∧ ∀ i, V i t x = 0) :
    ∃ U : ℝ → Phase → ℝ, SpatiallySmooth a b U ∧ (∀ x, U a x = 0) ∧
      (∀ t ∈ Icc a b, ∀ x ∉ K, U t x = 0) ∧
      ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => U s x)
        (Linear.diffusion (fun i => V i t x) (U t) x + F t x) (Icc a b) t := by
  by_cases hab : a ≤ b
  · have H : Slab a b K V F := ⟨hab, hK, hV, hF, hs⟩
    obtain ⟨c, hc⟩ := Cube.exists_containing hK
    obtain ⟨_, u, _, hu, h₀, hout, he, _⟩ := H.fourier_limit hc
    exact ⟨u, hu, h₀, hout, he⟩
  · refine ⟨fun _ _ => 0, .of_contDiff contDiff_const, fun _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    exact fun _ ht => (hab (ht.1.trans ht.2)).elim

end Landau.Galerkin
