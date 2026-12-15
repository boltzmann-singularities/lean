module

public import BoltzmannBlowup.Schwartz.Cascade
public import BoltzmannBlowup.Interpolation.Initial

/-!
# Global smoothness for small Schwartz data

Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`) asserts that the global
solution for a Schwartz datum below the focusing envelope is smooth.
We combine the initial interpolation, the characteristic estimates
for finite differences of the solution, and differentiation of its
integrated equation. The result `schwartz_smooth` includes time zero
and the focusing time, and allows any nonnegative datum in this class.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace BoltzmannBlowup

open Regular

/-- The solution of the integrated equation in the small envelope class
is jointly smooth for all nonnegative times when its initial
datum is a Schwartz function, as asserted in Remark 3. -/
theorem schwartz_smooth {k : Kernel} {d : ℝ} {g : SchwartzMap (Vel × Vel) ℝ} {f : Gas}
    (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hg : ∀ x v, 0 ≤ g (x,v) ∧ g (x,v) ≤ d * envelope k 0 x v)
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ f t x v ∧ f t x v ≤ 2 * d * envelope k t x v)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ))
    (he : ∀ t : ℝ, 0 ≤ t → ∀ z, moving f t z =
      g z + ∫ u in Icc 0 t, collision k (moving f) u z) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ) := by
  have h : Schwartz.Solution k d g (moving f) := by
    refine ⟨hd,hs,initial_schwartz_diff hg,?_,?_,he⟩
    · exact hc.comp (f := fun p : ℝ × Phase => (p.1,p.2.1 + p.1 • p.2.2,p.2.2))
        (by fun_prop) (fun _ hp => ⟨hp.1,mem_univ _⟩)
    · intro t ht z
      have hy : focusY t (z.1 + t • z.2) z.2 = Y z := by unfold focusY Y; module
      obtain ⟨hn,hb'⟩ := hb t ht (z.1 + t • z.2) z.2
      rw [moving,abs_of_nonneg hn]
      simpa only [envelope,hy,Schwartz.weight,neg_one_mul] using hb'
  intro p hp
  have h₀ : 0 ≤ p.1 := hp.1
  have ht : p.1 < p.1+1 := lt_add_one _
  have h' := contDiffOn_of_moving_slab (h.moving_smooth (h₀.trans_lt ht))
  refine (h' p ⟨⟨h₀,ht.le⟩,mem_univ _⟩).mono_of_mem_nhdsWithin ?_
  have hlt : ∀ᶠ q in 𝓝 p, q.1 < p.1+1 := (continuous_fst.tendsto p).eventually (gt_mem_nhds ht)
  filter_upwards [eventually_mem_nhdsWithin,hlt.filter_mono nhdsWithin_le_nhds] with q hq hqt
  exact ⟨⟨hq.1,hqt.le⟩,mem_univ _⟩

end BoltzmannBlowup
