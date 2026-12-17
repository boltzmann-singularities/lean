module

public import Landau.Linear.Smooth

/-!
# Restriction and gluing of spatially smooth families

In the method of steps for (3.3) (`eq:delay`), the previous solution is
sampled at a continuous time argument. New increments are joined at the
endpoints of closed intervals. Spatial regularity and one-sided time
derivatives pass through these joins.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Landau.Linear

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b c d : ℝ}

namespace SpatiallySmooth

variable {f g : ℝ → E → Y}

/-- Spatially smooth families agree in regularity if they agree at
all times under consideration. -/
theorem congr (hf : SpatiallySmooth a b f) (he : ∀ t ∈ Icc a b, g t = f t) :
    SpatiallySmooth a b g := by
  refine ⟨fun t ht => by rw [he t ht]; exact hf.smooth t ht, fun k =>
    (hf.joint k).congr ?_⟩
  intro p hp
  exact congrArg (fun u => iteratedFDeriv ℝ k u p.2) (he _ hp.1)

/-- Restriction to a smaller slab. -/
theorem mono (hf : SpatiallySmooth a b f) (h : Icc c d ⊆ Icc a b) :
    SpatiallySmooth c d f :=
  ⟨fun _ ht => hf.smooth _ (h ht), fun k =>
    (hf.joint k).mono (prod_mono h Subset.rfl)⟩

/-- Continuous changes of the time variable preserve all spatial regularity. -/
theorem comp_time (hf : SpatiallySmooth a b f) {τ : ℝ → ℝ}
    (hτ : ContinuousOn τ (Icc c d)) (h : MapsTo τ (Icc c d) (Icc a b)) :
    SpatiallySmooth c d (fun t => f (τ t)) := by
  refine ⟨fun _ ht => hf.smooth _ (h ht), fun k => ?_⟩
  exact (hf.joint k).comp (f := fun p : ℝ × E => (τ p.1, p.2))
    ((hτ.comp (s := Icc c d ×ˢ (univ : Set E)) continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk
      continuous_snd.continuousOn) (fun _ hp => ⟨h hp.1, hp.2⟩)

/-- The adjacent slabs are closed, so joint continuity glues at the join. -/
theorem union (hf : SpatiallySmooth a b f) (hg : SpatiallySmooth b c f)
    (hab : a ≤ b) (hbc : b ≤ c) : SpatiallySmooth a c f := by
  constructor
  · intro t ht
    rw [← Icc_union_Icc_eq_Icc hab hbc] at ht
    exact ht.elim (hf.smooth t) (hg.smooth t)
  · intro k
    rw [← Icc_union_Icc_eq_Icc hab hbc, union_prod]
    exact (hf.joint k).union_of_isClosed (hg.joint k)
      (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)

end SpatiallySmooth

/-- On a singleton time interval any proposed time derivative works. -/
theorem hasDerivWithinAt_single (f : ℝ → Y) (v : Y) (a : ℝ) :
    HasDerivWithinAt f v (Icc a a) a := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε _
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain rfl := (mem_Icc.mp hy).1.antisymm (mem_Icc.mp hy).2
  simp

/-- Glue a common derivative field from the two closed slabs. The only
time where both derivatives are needed is the join. -/
theorem hasDerivWithinAt_union {f g : ℝ → Y} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hr : ∀ t ∈ Icc b c, HasDerivWithinAt f (g t) (Icc b c) t)
    (t : ℝ) (ht : t ∈ Icc a c) : HasDerivWithinAt f (g t) (Icc a c) t := by
  rcases lt_trichotomy t b with h | rfl | h
  · refine (hl _ ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with y hy hy' using ⟨hy.1, le_of_lt hy'⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hl _ ⟨hab, le_rfl⟩).union (hr _ ⟨le_rfl, hbc⟩)
  · refine (hr _ ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with y hy hy' using ⟨le_of_lt hy', hy.2⟩

end Landau.Linear
