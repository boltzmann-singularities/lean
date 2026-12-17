module

public import Landau.Linear.Operator
public import Landau.Galerkin.Main
public import Landau.Bernstein.Maximum

/-!
# Linear increments and positivity for the delayed construction

In §3.1 (`eq:delay`) the datum at a join need not be compactly
supported. We subtract this datum and solve for a compactly supported
increment by Fourier–Galerkin approximation. A point where every column and the source vanish remains
fixed. The maximum principle from §3.2, applied to the negative solution,
gives positivity when the source is strictly positive at any possible
zero of the solution.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ} {V : Fin 3 → ℝ → E → E} {u F : ℝ → E → ℝ}

/-- Points where the columns and source vanish stay fixed throughout the slab. -/
theorem stationary (hu : SpatiallySmooth a b u)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x)
      (diffusion (fun i => V i t x) (u t) x + F t x) (Icc a b) t)
    (x : E) (hx : ∀ t ∈ Icc a b, F t x = 0 ∧ ∀ i, V i t x = 0)
    (s : ℝ) (hs : s ∈ Icc a b) : u s x = u a x := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hd (t : ℝ) (ht : t ∈ Ioo a s) : HasDerivAt (fun τ => u τ x) 0 t := by
    have ht' := hsub (Ioo_subset_Icc_self ht)
    obtain ⟨hF, hV⟩ := hx t ht'
    have h := (he t ht' x).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))
    rw [diffusion_zero _ hV, hF, add_zero] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((hu.time x).mono hsub) (f' := fun _ => 0) hd intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using h.symm)

/-- The minimum principle for the positive reaction in (3.3). The right
hand side only needs strict positivity of its source at a prospective zero. -/
theorem positive {K : Set E} (hK : IsCompact K) (hu : SpatiallySmooth a b u)
    (hi : ∀ x, 0 < u a x) (ho : ∀ t ∈ Icc a b, ∀ x ∉ K, 0 < u t x)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x)
      (diffusion (fun i => V i t x) (u t) x + F t x) (Icc a b) t)
    (hf : ∀ t ∈ Icc a b, ∀ x, u t x = 0 → 0 < F t x) :
    ∀ t ∈ Icc a b, ∀ x, 0 < u t x := by
  have h : ∀ t ∈ Icc a b, ∀ x, -u t x < 0 := by
    refine Bernstein.compare_strict (u := fun t x => -u t x) hK hu.continuousOn.neg
      (fun x => neg_lt_zero.mpr (hi x)) (fun t ht x hx => neg_lt_zero.mpr (ho t ht x hx))
      (fun t ht => (hu.smooth t (Ioc_subset_Icc_self ht)).neg.of_le (by simp)) ?_
    intro t ht x hx _ hess
    have ht' := Ioc_subset_Icc_self ht
    have hD : 0 ≤ diffusion (fun i => V i t x) (u t) x := by
      apply Finset.sum_nonneg
      intro i _
      have hm := hess (V i t x)
      change fderiv ℝ (fderiv ℝ (-(u t))) x _ _ ≤ 0 at hm
      have hn : fderiv ℝ (-(u t)) = -fderiv ℝ (u t) := funext fun _ => fderiv_neg
      rw [hn, fderiv_neg, neg_apply, neg_apply, neg_nonpos] at hm
      rw [← second_eq_iterated]
      exact hm
    exact ⟨_, (he _ ht' x).fun_neg, neg_lt_zero.mpr
      (add_pos_of_nonneg_of_pos hD (hf _ ht' _ (neg_eq_zero.mp hx)))⟩
  exact fun t ht x => neg_lt_zero.mp (h _ ht x)

/-- Linear equation with arbitrary smooth datum. Compactness is required
only of the columns and the forcing, just as for the increment in §3.1. -/
theorem exists_forced {V : Fin 3 → ℝ → Phase → Phase} {F : ℝ → Phase → ℝ}
    (hV : ∀ i, SpatiallySmooth a b (V i)) (hF : SpatiallySmooth a b F)
    (K : Set Phase) (hK : IsCompact K)
    (hs : ∀ t ∈ Icc a b, ∀ x ∉ K, F t x = 0 ∧ ∀ i, V i t x = 0)
    {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ u : ℝ → Phase → ℝ, SpatiallySmooth a b u ∧ u a = g ∧
      (∀ t ∈ Icc a b, ∀ x ∉ K, u t x = g x) ∧
      ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x)
        (diffusion (fun i => V i t x) (u t) x + F t x) (Icc a b) t := by
  let G (t : ℝ) (x : Phase) := diffusion (fun i => V i t x) g x + F t x
  have hg' : SpatiallySmooth a b (fun _ => g) := .of_contDiff hg
  have hG : SpatiallySmooth a b G := (hg'.diffusion hV).add hF
  have hS (t : ℝ) (ht : t ∈ Icc a b) (x : Phase) (hx : x ∉ K) :
      G t x = 0 ∧ ∀ i, V i t x = 0 := by
    obtain ⟨hf, hv⟩ := hs t ht x hx
    exact ⟨by dsimp [G]; rw [diffusion_zero _ hv, hf, add_zero], hv⟩
  obtain ⟨U, hU, h₀, hout, hd⟩ := Galerkin.exists_solution a b V G hV hG K hK hS
  refine ⟨fun t x => g x + U t x, hg'.add hU, funext (fun x => by simp [h₀]),
    fun t ht x hx => by simp [hout t ht x hx], ?_⟩
  intro t ht x
  have h := (hd t ht x).const_add (g x)
  have hEq : diffusion (fun i => V i t x) (U t) x + G t x =
      diffusion (fun i => V i t x) (g + U t) x + F t x := by
    dsimp [G]
    rw [diffusion_add _ hg (hU.smooth t ht)]
    ring
  rw [hEq] at h
  exact h

end Landau.Linear
