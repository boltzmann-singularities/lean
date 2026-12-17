module

public import Landau.Approximation.Slab

/-!
# Existence of the delayed approximations

We construct (3.3) (`eq:delay`) of §3.1 by the method of steps. For an
extension by at most 1/n the input remains in the preceding interval.
The same delayed equation holds on both closed slabs. Consequently
the time derivatives agree at the join, including the derivatives of
all spatial orders.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
open Landau.Linear (SpatiallySmooth)

namespace Landau

namespace Approximation

variable {ε T S : ℝ} {n : ℕ} {g : ℝ → Phase → ℝ}

/-- Identification of the two right-hand sides at a time where the
current and delayed slices are prescribed. -/
theorem delayedRhs_eq {h G : ℝ → Phase → ℝ} {t : ℝ}
    (hd : g (delay n t) = h t) (hg : g t = G t) :
    delayedRhs ε n g t = frozenRhs ε n h G t := by
  funext q
  unfold delayedRhs frozenRhs
  rw [hd, hg]

/-- The starting slab consists of the single initial time. -/
theorem exists_zero (hε : 0 < ε) (hn : 0 < n) :
    ∃ g, Approximation ε n 0 g := by
  have hs : ContDiff ℝ ∞ initial := P_contDiff.of_le (by simp)
  have hp (q : Phase) : 0 < initial q := P_pos _ _
  let h := fun (_ : ℝ) => initial
  have hh : SpatiallySmooth 0 0 h := .of_contDiff hs
  obtain ⟨g, hg⟩ := exists_step hε hn le_rfl zero_lt_one hh
    (fun _ _ => hp) (fun _ _ _ _ => rfl) hs hp
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 0) :
      delayedRhs ε n g t = frozenRhs ε n h g t := by
    apply delayedRhs_eq _ rfl
    have hd := delay_mem n ht.1
    rw [hd.1.antisymm (hd.2.trans ht.2) |>.symm]
    exact hg.initial_eq
  exact ⟨g, hε, hn, ⟨le_rfl, zero_lt_one⟩, hg.smooth, hg.rhs_smooth.congr hr,
    hg.initial_eq, fun t ht q hq => hg.stationary _ ht _ (cutoff_eq_zero hn hq),
    hg.positive, fun t ht q => (hg.equation _ ht _).congr_deriv (congrFun (hr _ ht).symm q)⟩

/-- The delay maps the whole enlarged slab to the known interval. -/
theorem mapsTo_delay (hT : 0 ≤ T) (hℓ : S ≤ T + 1 / (n : ℝ)) :
    MapsTo (delay n) (Icc 0 S) (Icc 0 T) :=
  fun _ ht => ⟨le_max_right _ _, max_le (sub_le_iff_le_add.mpr (ht.2.trans hℓ)) hT⟩

/-- Extend one step, preserving all derivatives at the joining time. -/
theorem extend (hg : Approximation ε n T g) (hTS : T ≤ S)
    (hS : S < 1) (hℓ : S ≤ T + 1 / (n : ℝ)) : ∃ w, Approximation ε n S w := by
  have hT := hg.time.1
  let h := fun t => g (delay n t)
  have hm := mapsTo_delay hT hℓ
  have hm' : MapsTo (delay n) (Icc T S) (Icc 0 T) :=
    hm.mono_left (Icc_subset_Icc hT le_rfl)
  have hs : SpatiallySmooth T S h := hg.smooth.comp_time (continuous_delay n).continuousOn hm'
  have hj : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨G, hG⟩ := exists_step hg.pos hg.index_pos hT hS hs
    (fun _ ht => hg.positive _ (hm' ht)) (fun _ ht => hg.outside _ (hm' ht))
    (hg.smooth.smooth _ hj) (hg.positive _ hj)
  let w := fun t => if t ≤ T then g t else G t
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) : w t = g t := ite_eq_left ht.2
  have hr (t : ℝ) (ht : t ∈ Icc T S) : w t = G t := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact (hl T hj).trans hG.initial_eq.symm
    · exact ite_eq_right ht'.not_ge
  have hd (t : ℝ) (ht : t ∈ Icc 0 S) : w (delay n t) = h t := hl _ (hm ht)
  have hrl (t : ℝ) (ht : t ∈ Icc 0 T) :
      delayedRhs ε n w t = delayedRhs ε n g t :=
    delayedRhs_eq (h := h) (G := g) (hd t ⟨ht.1, ht.2.trans hTS⟩) (hl t ht)
  have hrr (t : ℝ) (ht : t ∈ Icc T S) :
      delayedRhs ε n w t = frozenRhs ε n h G t :=
    delayedRhs_eq (hd t ⟨hT.trans ht.1, ht.2⟩) (hr t ht)
  refine ⟨w, hg.pos, hg.index_pos, ⟨hT.trans hTS, hS⟩,
    (hg.smooth.congr hl).union (hG.smooth.congr hr) hT hTS,
    (hg.rhs_smooth.congr hrl).union (hG.rhs_smooth.congr hrr) hT hTS,
    (hl 0 ⟨le_rfl, hT⟩).trans hg.initial_eq, ?_, ?_, ?_⟩
  · intro t ht q hq
    rw [← Icc_union_Icc_eq_Icc hT hTS] at ht
    rcases ht with ht | ht
    · rw [hl t ht, hg.outside t ht q hq]
    · rw [hr t ht, hG.stationary t ht q (cutoff_eq_zero hg.index_pos hq), hg.outside T hj q hq]
  · intro t ht q
    rw [← Icc_union_Icc_eq_Icc hT hTS] at ht
    rcases ht with ht | ht
    · rw [hl t ht]
      exact hg.positive _ ht q
    · rw [hr t ht]
      exact hG.positive _ ht q
  · intro t ht q
    refine Linear.hasDerivWithinAt_union (f := fun r => w r q)
      (g := fun r => delayedRhs ε n w r q) hT hTS ?_ ?_ t ht
    · intro r hrt
      rw [hrl r hrt]
      exact (hg.equation _ hrt q).congr (fun s hst => congrFun (hl s hst) q) (congrFun (hl r hrt) q)
    · intro r hrt
      rw [hrr r hrt]
      exact (hG.equation _ hrt q).congr (fun s hst => congrFun (hr s hst) q) (congrFun (hr r hrt) q)

end Approximation

/-- Existence in §3.1 for each positive delay index, arbitrary positive
amplitude and arbitrary terminal time strictly before focusing. -/
theorem exists_approximation {ε : ℝ} {n : ℕ} {T : ℝ}
    (hε : 0 < ε) (hn : 0 < n) (hT : T ∈ Ico (0 : ℝ) 1) :
    ∃ g, Approximation ε n T g := by
  have hi (k : ℕ) : ∀ S ∈ Ico (0 : ℝ) 1, S ≤ k * (1 / (n : ℝ)) →
      ∃ g, Approximation ε n S g := by
    induction k with
    | zero =>
      intro S hS h
      rw [Nat.cast_zero, zero_mul] at h
      rw [h.antisymm hS.1]
      exact Approximation.exists_zero hε hn
    | succ k ih =>
      intro S hS h
      rw [Nat.cast_succ, add_mul, one_mul] at h
      have hd := delay_mem n hS.1
      obtain ⟨g, hg⟩ := ih (delay n S) ⟨hd.1, hd.2.trans_lt hS.2⟩
        (max_le (sub_le_iff_le_add.mpr h) (by positivity))
      exact hg.extend hd.2 hS.2 (sub_le_iff_le_add.mp (le_max_left _ _))
  apply hi n T hT
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  exact hT.2.le

end Landau
